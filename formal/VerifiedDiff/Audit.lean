import Lean

open Lean Elab Command

namespace VerifiedDiffAuditTools

private def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

private def inScope (name : Name) : Bool :=
  (`VerifiedDiff).isPrefixOf name || (`VerifiedDiffRust).isPrefixOf name ||
  name.toString.startsWith "_private.VerifiedDiff."

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut count := 0
  for (name, _) in env.constants.toList do
    if inScope name then
      let axioms ← liftCoreM (collectAxioms name)
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "{name} depends on forbidden axiom {axiomName}"
      count := count + 1
  logInfo m!"axiom audit: {count} project declarations; allowed {allowed}"

private partial def sourceModules (dir : System.FilePath) (modulePrefix : Name) : IO (List Name) := do
  let mut found := []
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      found := found ++ (← sourceModules entry.path (modulePrefix.str entry.fileName))
    else if entry.path.extension == some "lean" then
      found := (modulePrefix.str entry.path.fileStem.get!) :: found
  return found

elab "#audit_modules" : command => do
  let env ← getEnv
  let modules ← sourceModules "formal/VerifiedDiff" `VerifiedDiff
  for name in modules do
    unless env.header.moduleNames.contains name do
      throwError "unimported project module: {name}"
  logInfo m!"module audit: all {modules.length} project modules imported"

elab "#audit_theorem " name:ident : command => do
  let env ← getEnv
  match env.find? name.getId with
  | some (.thmInfo _) => pure ()
  | _ => throwError "required proof is missing or not a theorem: {name.getId}"

end VerifiedDiffAuditTools
