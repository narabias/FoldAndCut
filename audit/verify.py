"""Build the library in a fresh directory using Lean 4.8 and a local Mathlib cache."""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, tempfile

root = Path(__file__).resolve().parents[1]
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default="lean")
parser.add_argument("--mathlib", type=Path, default=Path(".lake/packages/mathlib"))
parser.add_argument("--packages", type=Path, default=Path(".lake/packages"))
args = parser.parse_args()
modules = Path("audit/modules.txt").read_text().splitlines()
files = [Path(m.replace(".", "/") + ".lean") for m in modules]
assert len(set(files)) == len(files)
assert set(files) == set(Path("WeakFold").rglob("*.lean")) | {Path("WeakFold.lean")}
replay = Path("audit/Replay.lean").read_text("utf-8").split("def files", 1)[1].split("def main", 1)[0]
assert re.findall(r"\x60([\w.]+)", replay) == modules
build = Path(tempfile.mkdtemp(prefix="fold-"))
print("Building in", build, flush=True)
paths = [build, args.mathlib.resolve()/".lake/build/lib"]
paths.extend(pkg/".lake/build/lib" for pkg in args.packages.resolve().iterdir() if pkg.is_dir())
os.environ["LEAN_PATH"] = os.pathsep.join(map(str, paths))
os.environ["PATH"] = str(Path(args.lean).resolve().parent) + os.pathsep + os.environ["PATH"]

def run(*flags):
    proc = subprocess.run([args.lean, *flags], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = proc.stdout.decode("utf8").replace("\r\n", "\n")
    if proc.returncode or re.search(r"warning:|error:|sorryAx", out):
        print(out)
        raise SystemExit("Lean verification failed")
    return out

version = run("--version")
assert "version 4.8.0," in version
record = [version]
for f in files:
    code = f.read_bytes()
    if re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", code):
        raise SystemExit(f"Review {f}")
    msg = f"Checking {f.as_posix()}   SHA256 {hashlib.sha256(code).hexdigest()}"
    print(msg, flush=True)
    obj = build / f.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    record.append(msg + "\n")
    record.append(run("-o", obj, f))
    assert code == f.read_bytes()
record.append(run("audit/Statements.lean"))
record.append(f"Checked {len(files)} modules from source.\n")
result = run("--run", "audit/Replay.lean")
assert "Kernel replay succeeded." in result
print(result)
Path("verification.txt").write_text("".join(record), encoding="utf8", newline="\n")
Path("audit/replay.txt").write_text(result, encoding="utf8", newline="\n")
