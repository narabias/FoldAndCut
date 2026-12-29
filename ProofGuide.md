# Proof guide

The common namespace is `WeakFold.Euclid`. The [manuscript](https://github.com/narabias/FoldAndCut/tree/main/paper) uses face dimensions, whereas a Lean level is indexed by an upper bound on the number of vertices. Thus a face of dimension $j$ enters at level $j+1$. Coordinate indices start at zero in both.

## Checking the standalone Lean archive

Install Git and [Elan](https://github.com/leanprover/elan) and run the following commands from the directory containing `lean-toolchain`.

```sh
lake exe cache get
lake build
lake env lean audit/Statements.lean
lake env lean audit/Review.lean
lake env lean --run audit/Replay.lean
```

The [supplementary checks](audit/Review.lean) restate the preimages as set equalities and verify the extension criterion for finite unions of polytopes. The final replay checks the 38 library modules against the Lean kernel with the Mathlib dependencies loaded. OpenAI Codex contributed to the mathematical construction, formalization, exposition and checks.

## From the paper to the code

| Paper | Key declarations |
| --- | --- |
| §1 | [fold_cut_explicit](WeakFold/Explicit.lean), [strong_weak_fold_and_cut](WeakFold/Main.lean), [signed_fold](WeakFold/Signed.lean) |
| §2 | [selected_on_cell](WeakFold/Extension/Cells.lean), [exact_extension_iff](WeakFold/Extension/Criterion.lean), [radial_extension](WeakFold/Extension/Radial.lean) |
| §3 | [glue_germs and thick_short_path](WeakFold/Collar/Thickening.lean), [compact_compress](WeakFold/Compression/Euclidean.lean), [sphere_compress](WeakFold/Compression/Link.lean) |
| §4 | [carrier_chart](WeakFold/Geometry/Sectors.lean), [inherit_normal and inherit_product](WeakFold/Geometry/Compatibility.lean), [NormalData](WeakFold/Normal/Recursion.lean) |
| §5 | [fan_germs and rim_short](WeakFold/Fan/Local.lean), [rim_pad](WeakFold/Fan/Truncation.lean), [sector_fill](WeakFold/Fan/Extension.lean), [normal_system](WeakFold/Fan/Assembly.lean) |
| §6 | [boundary_padding](WeakFold/Collar/Padding.lean), [higher_faces](WeakFold/Collar/Face.lean), [build_levels](WeakFold/Assembly/Levels.lean), [exact_fold](WeakFold/Main.lean) |
| §7 | [Statements](audit/Statements.lean), [Replay](audit/Replay.lean) |

## How the two inductions meet

The descending induction in `normal_recursion` asks for one link at a time, assuming only the maps of strict cofaces. For each such request `build_fan` runs an ascending induction on sector rank, retaining old directions in a truncated cone. This gives `normal_system`. The other ascending induction uses `higher_faces` to fill each Euclidean simplex with this fixed system. The two routes `weak_fold_and_cut` and `via_fillings` share the same construction. Neither theorem takes an unproved filling assumption.

The finite-data interfaces serve different purposes. `PiecesOn` gives finitely many distance-preserving labels on a subset. `Cells` requires a finite stock of vertices generating convex pieces within the subset. `Sheets` makes the global rigid motions available for a continuous selection. `PolyFold` encodes an affine arrangement on the whole ambient space. The last step of [Explicit](WeakFold/Explicit.lean) constructs the actual closed cover and uses affine isometric equivalences.

## Import migration

Use `import WeakFold` for the full API. For a narrower import prefix each new path below with `WeakFold.`. The old `Complete` module has been split between `Fan.Assembly`, `Main` and `Signed`. The former root's explicit theorem is in `Explicit`. Existing qualified theorem names are retained.

| New module | Former modules | Role |
| --- | --- | --- |
| [Extension.Invariant](WeakFold/Extension/Invariant.lean) | ZeroSet | Zero-set invariant for one-point extensions |
| [Extension.Metric](WeakFold/Extension/Metric.lean) | Metric, Cone | Metric rigidity and the cone update |
| [Extension.Construction](WeakFold/Extension/Construction.lean) | Start, Sheets, Extension | Positive initialization, reflection and iteration over anchors |
| [Extension.Cells](WeakFold/Extension/Cells.lean) | Cover, Poly | Finite convex covers and rigidity on arrangement cells |
| [Statement](WeakFold/Statement.lean) | Theorem | Skeleton flags and the packaged existence statement |
| [Extension.Criterion](WeakFold/Extension/Criterion.lean) | (new) | The exact extension criterion |
| [Extension.Radial](WeakFold/Extension/Radial.lean) | Radial | Norm-preserving extension and homogeneous lifting |
| [Compression.Euclidean](WeakFold/Compression/Euclidean.lean) | Compress | Compression by scalar folds on compact sets |
| [Examples.Graph](WeakFold/Examples/Graph.lean) | Graph, Intervals, GraphFold | A direct construction for straight-line graphs |
| [Polyhedra.Refinement](WeakFold/Polyhedra/Refinement.lean) | Cuts, Refine | Finite cuts and stability under composition |
| [Assembly.Local](WeakFold/Assembly/Local.lean) | Reduction, Gluing, Atlas | Local criteria and finite gluing |
| [Geometry.Carriers](WeakFold/Geometry/Carriers.lean) | Carrier, Star | Minimal faces and simultaneous local charts |
| [Geometry.Sectors](WeakFold/Geometry/Sectors.lean) | Projection, Fan | Normal sectors and changes of carrier |
| [Geometry.Compatibility](WeakFold/Geometry/Compatibility.lean) | Transport, Nested | Nested normal and affine products |
| [Normal.Recursion](WeakFold/Normal/Recursion.lean) | Discrete, Centers, NormalData, Recursion | Descending induction on the original faces |
| [Normal.Links](WeakFold/Normal/Links.lean) | UnitCone, LinkLift, Blocks | Unit links, homogeneous data and coordinate blocks |
| [Assembly.Panels](WeakFold/Assembly/Panels.lean) | Collar, Panel, Keep | Local product estimates and preservation under compression |
| [Assembly.Skeleton](WeakFold/Assembly/Skeleton.lean) | Skeleton, Raise | Compression and the successor step on the Euclidean skeleton |
| [Assembly.Levels](WeakFold/Assembly/Levels.lean) | Edges, EdgeFill, Assembly | The base cases and the induction over all faces |
| [Geometry.Links](WeakFold/Geometry/Links.lean) | LinkChart, LinkCompact, Dimension | Link charts, compactness and rank |
| [Geometry.Generators](WeakFold/Geometry/Generators.lean) | Generators, Hemisphere | Simplicial generators and a separating functional |
| [Compression.Angular](WeakFold/Compression/Angular.lean) | Mirror, Angle, Angular | Angular compression by plane reflections |
| [Compression.Link](WeakFold/Compression/Link.lean) | Cap, Preserve, FanFinish, FanPanel | Global link estimates that preserve upper normal maps |
| [Polyhedra.Rigidity](WeakFold/Polyhedra/Rigidity.lean) | RigidCover, PolyCells | From finitely many isometric labels to convex cells |
| [Collar.Thickening](WeakFold/Collar/Thickening.lean) | Germ, Thick | Gluing local representatives and thickening shortness |
| [Collar.Boundary](WeakFold/Collar/Boundary.lean) | Boundary, LocalBand | A single short map near the old faces |
| [Collar.Padding](WeakFold/Collar/Padding.lean) | Trim, Padding | A finite polyhedral collar with controlled zero sets |
| [Collar.Coordinates](WeakFold/Collar/Coordinates.lean) | Coordinates, BlockExtension | Extension in the active coordinate space |
| [Collar.Face](WeakFold/Collar/Face.lean) | FaceTheorem | Filling a Euclidean simplex with a prescribed collar |
| [Fan.Local](WeakFold/Fan/Local.lean) | SectorBase, FanGerms, SectorPatch | Homogeneous local representatives and shortness near the rim |
| [Fan.Truncation](WeakFold/Fan/Truncation.lean) | Truncated, RimPad | Truncated sectors and a polyhedral collar at positive radius |
| [Fan.Extension](WeakFold/Fan/Extension.lean) | RadialBlock, SectorFill | Filling a sector by homogeneous extension |
| [Fan.Assembly](WeakFold/Fan/Assembly.lean) | FanRaise, Complete | Combining sectors and constructing the normal system |
| [Main](WeakFold/Main.lean) | Complete | Weak fold-and-cut and exact coordinate zero sets |
| [Signed](WeakFold/Signed.lean) | Complete | Independent signs on components of the complement |
| [Explicit](WeakFold/Explicit.lean) | WeakFold | Finite closed polyhedra and the statement in Mathlib vocabulary |
| [Examples.Comparisons](WeakFold/Examples/Comparisons.lean) | Local | Abstract distance comparisons for product charts |

## Regression check

The optional [comparison](audit/Compare.lean) reads the old compiled modules directly, using the old verification log for their names. With the new project built, run

```sh
lake env lean --run audit/Compare.lean OLD/verification.txt OLD_BUILD_DIR
```

The old build directory must contain the 74 original flat `.olean` files. The comparison examines non-internal safe public declarations in the WeakFold namespace, using Lean expression equality for the types. It does not compare proof bodies. The [result](audit/comparison.txt) is separate from the fresh kernel replay.
