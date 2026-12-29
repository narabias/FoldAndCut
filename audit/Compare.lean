import Lean
open Lean

/-!
Optional regression check against the original flat library.
Read old types directly from its compiled files. Compare every named public
declaration below WeakFold with the one in the new build, modulo binder names.
The two trees need not be imported into the same environment.
-/
def publicTypes (path : System.FilePath) : IO (Array (Name × Expr)) := do
  let (data, _) ← readModuleData path
  let mut decls := #[]
  for ci in data.constants do
    if (`WeakFold).isPrefixOf ci.name && !ci.name.isInternal &&
        !ci.isUnsafe && !ci.isPartial then
      decls := decls.push (ci.name, ci.type)
  return decls

def main (args : List String) : IO Unit := do
  let [oldLog, oldPath] := args
    | throw <| IO.userError "Expected old verification.txt and old olean directory"
  initSearchPath (← findSysroot)
  let mut current : HashMap Name Expr := {}
  for line in (← IO.FS.lines "audit/modules.txt") do
    let m := line.trim.toName
    for (name, ty) in ← publicTypes (← findOLean m) do
      current := current.insert name ty
  let mut checked := 0
  let mut bad := 0
  let mut mods := 0
  for line in (← IO.FS.lines oldLog) do
    if line.startsWith "Checking " then
      let file := ((line.drop 9).splitOn " ").head!
      mods := mods + 1
      for (name, ty) in ← publicTypes ((System.FilePath.mk oldPath / file).withExtension "olean") do
        checked := checked + 1
        unless current.find? name == some ty do
          IO.println s!"Missing or changed type: {name}"
          bad := bad + 1
  IO.println s!"Compared {checked} public declarations from {mods} original modules."
  if mods != 74 || checked == 0 || bad != 0 then
    throw <| IO.userError s!"Comparison failed ({bad} differences)."
  IO.println "All compared declaration types agree."
