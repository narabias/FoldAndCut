import Lean
import Lean.Replay

open Lean

def roots : Array Import := #[
  {module := `Mathlib.Analysis.Convex.Join},
  {module := `Mathlib.Analysis.Convex.SimplicialComplex.Basic},
  {module := `Mathlib.Analysis.Convex.StrictConvexBetween},
  {module := `Mathlib.Analysis.InnerProductSpace.PiL2},
  {module := `Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional},
  {module := `Mathlib.Tactic.Linarith},
  {module := `Mathlib.Tactic.Positivity},
  {module := `Mathlib.Tactic.Ring}]

def files : List Name := [
  `WeakFold.Extension.Invariant,
  `WeakFold.Extension.Metric,
  `WeakFold.Extension.Construction,
  `WeakFold.Extension.Cells,
  `WeakFold.Statement,
  `WeakFold.Extension.Criterion,
  `WeakFold.Extension.Radial,
  `WeakFold.Compression.Euclidean,
  `WeakFold.Examples.Graph,
  `WeakFold.Polyhedra.Refinement,
  `WeakFold.Assembly.Local,
  `WeakFold.Geometry.Carriers,
  `WeakFold.Geometry.Sectors,
  `WeakFold.Geometry.Compatibility,
  `WeakFold.Normal.Recursion,
  `WeakFold.Normal.Links,
  `WeakFold.Assembly.Panels,
  `WeakFold.Assembly.Skeleton,
  `WeakFold.Assembly.Levels,
  `WeakFold.Geometry.Links,
  `WeakFold.Geometry.Generators,
  `WeakFold.Compression.Angular,
  `WeakFold.Compression.Link,
  `WeakFold.Polyhedra.Rigidity,
  `WeakFold.Collar.Thickening,
  `WeakFold.Collar.Boundary,
  `WeakFold.Collar.Padding,
  `WeakFold.Collar.Coordinates,
  `WeakFold.Collar.Face,
  `WeakFold.Fan.Local,
  `WeakFold.Fan.Truncation,
  `WeakFold.Fan.Extension,
  `WeakFold.Fan.Assembly,
  `WeakFold.Main,
  `WeakFold.Signed,
  `WeakFold.Explicit,
  `WeakFold.Examples.Comparisons,
  `WeakFold]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules roots {} (trustLevel := 0)
  let mut cs : HashMap Name ConstantInfo := {}
  let mut auxCount := 0
  let mut proofCount := 0
  for file in files do
    let (data, _) ← readModuleData (← findOLean file)
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if (ci.name.toString.splitOn "_cstage").length == 1 &&
            (ci.name.toString.splitOn "_spec_").length == 1 then
          throw <| IO.userError s!"Uncheckable declaration {ci.name}"
        auxCount := auxCount + 1
        continue
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Placeholder in {ci.name}"
      match ci with
      | .axiomInfo _ => throw <| IO.userError s!"Extra axiom {ci.name}"
      | .thmInfo _ => proofCount := proofCount + 1
      | _ => pure ()
      if env.contains ci.name then
        throw <| IO.userError s!"Name already in base environment {ci.name}"
      cs := cs.insert ci.name ci
  IO.println s!"Read {files.length} project modules. Replaying {cs.size} declarations ({proofCount} theorem declarations, including generated ones)."
  IO.println s!"Excluded {auxCount} compiler-generated runtime helpers."
  let checked ← env.replay cs
  for (name, _) in cs.toList do
    unless checked.contains name do
      throw <| IO.userError s!"Missing declaration {name}"
  for name in [`WeakFold.Euclid.weak_fold_and_cut, `WeakFold.Euclid.via_fillings,
               `WeakFold.Euclid.strong_weak_fold_and_cut, `WeakFold.Euclid.signed_fold,
               `WeakFold.Euclid.exact_extension_iff, `WeakFold.Euclid.fold_cut_explicit] do
    let some (.thmInfo th) := checked.find? name | throw <| IO.userError s!"Missing theorem {name}"
    if name == `WeakFold.Euclid.weak_fold_and_cut || name == `WeakFold.Euclid.via_fillings then
      unless th.type == mkConst `WeakFold.Euclid.FullStatement do
        throw <| IO.userError s!"Unexpected type for {name}"
    IO.println s!"Rechecked {name}"
  IO.println "Kernel replay succeeded."
