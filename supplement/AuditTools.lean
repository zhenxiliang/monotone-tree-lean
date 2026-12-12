import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Supplemental audit of the name-resolved dependencies of a proof.
Uses the kernel's copy of the constants, not the textual import list. -/
namespace IndependentAudit
open Lean

def project (m : Name) : Bool :=
  (`TreeAudit).isPrefixOf m || m == `Acceptance

def dependencies (e : Environment) (names : Array Name) : CollectAxioms.State :=
  (((names.forM CollectAxioms.collect).run e).run {}).2

def audit (e : Environment) (finalName : Name) (expected : Array Name)
    (targetFiles : Nat) : Elab.Command.CommandElabM Unit := do
  let h := e.header
  let mut modules : Nat := 0
  let mut roots := #[]
  let mut declarations : Nat := 0
  let mut localAxioms : Array Name := #[]
  let mut runtimeOnly : Array Name := #[]
  let mut projectNames : NameSet := {}
  for (m, info) in h.moduleNames.zip h.moduleData do
    if project m then
      modules := modules + 1
      for ci in info.constants do
        declarations := declarations + 1
        projectNames := projectNames.insert ci.name
        if ci.isTheorem then
          roots := roots.push ci.name
        if ci.isUnsafe || ci.isPartial then
          runtimeOnly := runtimeOnly.push ci.name
        if let .axiomInfo _ := ci then
          localAxioms := localAxioms.push ci.name
          unless ci.isUnsafe do
            throwError "Project logical axiom in raw module data {ci.name}"
  unless modules == targetFiles || targetFiles == 0 do
    throwError "Expected {targetFiles} project modules, found {modules}"
  let some (.thmInfo _) := e.checked.get.find? finalName |
    throwError "Main result missing or not a theorem"
  let relevant := dependencies e #[finalName]
  let mut localCount : Nat := 0
  for n in relevant.visited do
    if projectNames.contains n then localCount := localCount + 1
  for n in expected do
    unless relevant.visited.contains n do
      throwError "Missing from proof term dependency graph {n}"
  for a in relevant.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected proof axiom {a}"
  logInfo m!"Checked {modules} imported project modules and {declarations} declaration entries"
  logInfo m!"{finalName} reaches {localCount} project declarations including all {expected.size} required dependencies"
  logInfo m!"Main proof axioms {relevant.axioms}"
  logInfo m!"Raw axiom entries {localAxioms.size}, all runtime-only unsafe declarations"
  let combined := dependencies e roots
  for helper in runtimeOnly do
    if combined.visited.contains helper || relevant.visited.contains helper then
      throwError "Runtime-only helper present in the proof dependency graph {helper}"
  logInfo m!"Checked exclusion of {runtimeOnly.size} runtime-only helpers from proof dependencies"
  for a in combined.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom in a project theorem {a}"
  logInfo m!"All {roots.size} project theorem entries, including private helpers, use only {combined.axioms}"
end IndependentAudit
