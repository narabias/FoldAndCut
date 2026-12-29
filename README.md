# FoldAndCut

[![Verify Lean proof](https://github.com/narabias/FoldAndCut/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/narabias/FoldAndCut/actions/workflows/verify.yml)
[![Lean 4.8.0](https://img.shields.io/badge/Lean-4.8.0-355B85)](lean-toolchain)
[![Code license](https://img.shields.io/badge/code-Apache--2.0-216A63)](LICENSE)

[Manuscript (PDF)](paper/weak-fold-and-cut.pdf) · [Main theorem in Lean](WeakFold/Explicit.lean#L46) · [Proof guide](ProofGuide.md) · [中文说明](README.zh-CN.md)

**One fold recovers every skeleton.** For the boundary of a tetrahedron, the three coordinate zero sets of the same map are the four vertices, the six closed edges taken together, and the whole boundary.

## Weak fold-and-cut in arbitrary dimensions

For a finite geometric simplicial complex $K$ in $\mathbb R^n$ whose faces have at most $n$ vertices, one continuous piecewise isometry $F$ into the closed positive orthant satisfies

$$
F_i(x)=0\quad\Longleftrightarrow\quad x\in K_i
\qquad (0\le i<n).
$$

Here $K_i$ is the union of the original faces of dimension at most $i$. A finite family of closed polyhedra covers the entire ambient space. The map agrees with an affine isometric equivalence on each one and is globally nonexpansive. A signed variant prescribes a side independently on each component of the complement.

**Scope.** Overlap is allowed. The result concerns a final map, with no layer ordering or continuous motion. The input includes the triangulation.

## Read the public interface

```lean
import WeakFold

open WeakFold.Euclid

#check fold_cut_explicit
#check strong_weak_fold_and_cut
#check signed_fold
#check exact_extension_iff
```

- [Explicit](WeakFold/Explicit.lean) states the main theorem in Mathlib vocabulary and constructs a finite family of closed polyhedra.
- [Main](WeakFold/Main.lean) gives the flag formulation and the exact coordinate and stratum results.
- [Signed](WeakFold/Signed.lean) uses the connected components of the actual complement.
- [Criterion](WeakFold/Extension/Criterion.lean) characterizes extension with no new coordinate zeros.

The library has a single import root and 38 modules. [ProofGuide.md](ProofGuide.md) maps the paper to declarations and lists the modules behind each step. All diagnostic commands live outside the library.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan) and Git. Use the pinned Lean 4.8.0 toolchain and [Lake manifest](lake-manifest.json) for Mathlib v4.8.0.

```sh
lake exe cache get
lake build
lake env lean audit/Statements.lean
lake env lean audit/Review.lean
lake env lean --run audit/Replay.lean
```

The supplemental [Review.lean](audit/Review.lean) restates the flag and coordinate conclusions as set equalities. It proves the extension criterion from finite convex hulls and affine isometries with no `Cells` assumption. This file imports the library and is checked separately. It is outside the 38 modules in the replay log and the Python script.

The last command submits the library declarations again to the Lean kernel starting from the required Mathlib imports. It rejects additional axioms and placeholder proofs. It checks the types of both packaged results against `FullStatement`. The counts in the [replay log](audit/replay.txt) include generated declarations and omit compiler-generated runtime helpers. Replay uses Lean's own kernel and trusts its dependencies.

For a fresh build with an existing local cache run `python -X utf8 audit/verify.py` with Python 3.10 or later. Supply `--lean` with the Lean executable, `--mathlib` with a Mathlib source directory containing its cache, and `--packages` with the directory containing its dependency trees if they are outside the default project layout. The script writes [verification.txt](verification.txt) and [audit/replay.txt](audit/replay.txt). It retains the temporary build directory printed at startup for inspection. On Windows supply `-LeanBin`, `-Mathlib` and `-Packages` to the optional [PowerShell wrapper](Verify.ps1). Its defaults use Lean on PATH and the project's Lake packages. The [local verification log](verification.txt) and [kernel replay](audit/replay.txt) were produced using a local dependency cache.

## Provenance and verification

OpenAI Codex contributed substantially to the mathematical construction, Lean proofs, manuscript, and subsequent checks. The [manuscript](paper/) is a draft. Kernel checking concerns the formal statements relative to the pinned dependencies. Questions about priority and physical realizability remain separate.

To review the result, start with the quantifiers in [`fold_cut_explicit`](WeakFold/Explicit.lean). The [supplementary checks](audit/Review.lean) give literal preimage equalities and a version of the extension criterion with the input polytopes written out explicitly. Reports of discrepancies between those statements and the manuscript are welcome in [Issues](https://github.com/narabias/FoldAndCut/issues).

## Citation and licensing

Use [CITATION.cff](CITATION.cff) to cite the software and identify the tag or commit you checked. The Lean code, scripts and build configuration are licensed under [Apache-2.0](LICENSE). The [manuscript, LaTeX source and figures](paper/README.md#rights) are excluded from that license.

## Releases

Each [GitHub release](https://github.com/narabias/FoldAndCut/releases) includes a standalone Lean archive with a SHA-256 checksum. To publish a version, maintainers add the matching `releases/vX.Y.Z.md` notes, update the software version in `CITATION.cff`, and push that version tag. The workflow publishes only after verification succeeds for the tag.
