# FoldAndCut · Weak fold-and-cut theorem in arbitrary dimensions

**Does the fold-and-cut theorem extend to 3D, 4D and higher dimensions?** Yes, in the weak geometric model. This repository gives a [Lean 4 proof](WeakFold/Explicit.lean#L46-L59) for every finite dimension. Given a finite geometric simplicial complex of dimension less than the ambient dimension, a single hyperplane cut after folding recovers the entire complex exactly, with no extra points.

**What “weak” means.** The fold is a continuous map that acts rigidly on each of finitely many polyhedral pieces. Pieces may overlap. The theorem specifies the final map and leaves physical layer ordering and collision-free folding motion unresolved.

[中文说明](README.zh-CN.md) · 三维、四维和任意有限维的弱折剪问题已有 Lean 4 形式化证明，物理折叠过程仍需另行研究。

[![Verify Lean proof](https://github.com/narabias/FoldAndCut/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/narabias/FoldAndCut/actions/workflows/verify.yml)
[![Lean 4.8.0](https://img.shields.io/badge/Lean-4.8.0-355B85)](lean-toolchain)
[![Code license](https://img.shields.io/badge/code-Apache--2.0-216A63)](LICENSE)

[Research draft (PDF)](paper/weak-fold-and-cut.pdf) · [Proof guide](ProofGuide.md) · [Kernel replay](audit/replay.txt) · [Verified release v1.0.0](https://github.com/narabias/FoldAndCut/releases/tag/v1.0.0)

## One fold, several possible cuts

Consider the boundary of a tetrahedron in 3D. Apply the same fold in each experiment, then choose one of three coordinate planes for the cut. The table shows which original points land on that plane.

| Cutting plane in the folded space | Exact preimage in the original space |
| --- | --- |
| $y_0=0$ | The four vertices |
| $y_1=0$ | All six edges, including their endpoints |
| $y_2=0$ | The entire surface, including all four triangular faces |

In 4D, the boundary of a 4-simplex has five tetrahedral facets. A single three-dimensional hyperplane recovers their union. Three other coordinate hyperplanes recover the vertices, the edges and the triangular faces, respectively.

## The higher-dimensional fold-and-cut problem

Demaine and O'Rourke [asked in Section 5 of their survey](https://erikdemaine.org/papers/FUCG_MSRI/paper.pdf#page=37) whether a fold could align faces of several dimensions at once. In the weak model, one map gives exact preimages for all the original skeleta simultaneously.

For a finite geometric simplicial complex $K$ in $\mathbb R^n$ whose faces have at most $n$ vertices, one continuous piecewise isometry $F$ into the closed positive orthant satisfies

$$
F_i(x)=0\quad\Longleftrightarrow\quad x\in K_i
\qquad (0\le i<n).
$$

Here $K_i$ is the union of the original faces of dimension at most $i$. A finite family of closed polyhedra covers the entire ambient space. The map agrees with an affine isometric equivalence on each one and is globally nonexpansive. A signed variant prescribes a side independently on each component of the complement.

In particular, the last coordinate vanishes precisely on the whole input. For a triangulated polyhedral surface, the lower skeleta depend on the supplied triangulation, including any added diagonals.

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
