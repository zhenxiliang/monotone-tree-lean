import TreeAudit.AllDepths
import TreeAudit.Snapshot
import TreeAudit.LastThirteen
import TreeAudit.Counterexample
import TreeAudit.Reservations
import Lean.Util.CollectAxioms

/-!
Transitive axiom audit of theorem declarations in the TreeAudit namespace.
The only permitted non-computational principles are the three standard
ones named below. The universal proof is TreeAudit.one_extra in AllDepths.lean.
-/
open Lean
set_option maxHeartbeats 240000000 in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  let mut count := 0
  for (name, info) in env.constants do
    if (`TreeAudit).isPrefixOf name then
      if info.isTheorem then
        roots := roots.push name
        count := count + 1
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"TreeAudit: {count} theorem declarations; transitive axioms {result.axioms}"


#print TreeAudit.OneExtra
#print TreeAudit.one_extra
#check TreeAudit.all_depths
#check TreeAudit.binary_form
#check TreeAudit.optimal_slack
#check TreeAudit.alternatives
#check TreeAudit.sharp_binary_form
#check TreeAudit.Snapshot.count
#print axioms TreeAudit.one_extra
#print axioms TreeAudit.all_depths
#print axioms TreeAudit.alternatives
#print axioms TreeAudit.threshold_embedding
#print axioms TreeAudit.optimal_slack
#print axioms TreeAudit.original_conjecture
#print axioms TreeAudit.binary_form
#print axioms TreeAudit.sharp_binary_form
#print axioms TreeAudit.Original.equivalent
#print axioms TreeAudit.Original.without_restrictions
#print axioms TreeAudit.Original.necessary
#print axioms TreeAudit.Original.no_slack_fails
#print axioms TreeAudit.sharp_fourteen
#print axioms TreeAudit.Snapshot.count
#print axioms TreeAudit.Snapshot.equivalence
#print axioms TreeAudit.T19Range.through58
#print axioms TreeAudit.Fixed60.tree60
#print axioms TreeAudit.Fixed63.tree63
#print axioms TreeAudit.LastThirteen.all
#print axioms TreeAudit.LastThirteen.exact87
#print axioms TreeAudit.LastThirteen.exact97
#print axioms TreeAudit.Exhaustion.checked
#print axioms TreeAudit.Exhaustion.first_proved
#print axioms TreeAudit.Exhaustion.middle_proved
#print axioms TreeAudit.Exhaustion.last_proved
#print axioms TreeAudit.Exhaustion.upper
#print axioms TreeAudit.batch_one_extra
#print axioms TreeAudit.line_one_extra
#print axioms TreeAudit.large_embedding
