import TreeAudit
import Acceptance
import AuditTools

/-! Trace four finite families in the actual proof term. The two lists
were computed afresh from the leaf condition through depth 500. -/
open Lean
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

run_cmd do
  let grid : List Nat := [
    60, 63, 66, 70, 73, 76, 80, 83, 87, 90, 93, 97,
    100, 103, 107, 110, 113, 117, 120, 124, 127, 130, 134, 137,
    140, 144, 147, 151, 154, 157, 161, 164, 168, 171, 174, 178,
    181, 184, 188, 191, 195, 198, 201, 205, 208, 212, 215, 218,
    222, 225, 228, 232, 235, 239, 242, 245, 249, 252, 256, 259,
    262, 266, 269, 272, 276, 279, 283, 286]
  let batch : List Nat := [
    289, 293, 296, 300, 303, 306, 310, 313, 317, 320, 323, 327,
    330, 334, 337, 340, 344, 347, 350, 354, 357, 361, 364, 367,
    371, 374, 378, 381, 384, 388, 391, 395, 398, 401, 405, 408,
    412, 415, 418, 422, 425, 429, 432, 435, 439, 442, 446, 449,
    452, 456, 459, 462, 466, 469, 473, 476, 479, 483, 486, 490,
    493, 496]
  let mut targets := #[`TreeAudit.Exhaustion.sufficient, `TreeAudit.T19Range.through58,
    `TreeAudit.Exhaustion.checked, `TreeAudit.Exhaustion.upper, `TreeAudit.Coverage.checked_batch,
    `TreeAudit.Subtree.prune, `TreeAudit.Sweep.correct, `TreeAudit.large_embedding]
  for d in grid do
    let m := Name.str `TreeAudit ("Fixed" ++ toString d)
    targets := targets.push (Name.str m ("one" ++ toString d))
  for d in batch do
    targets := targets.push (Name.str `TreeAudit.Batch ("ready" ++ toString d))
  for i in [:128] do
    targets := targets.push (Name.str `TreeAudit.T16Checks ("c" ++ toString i))
  for i in [:1024] do
    targets := targets.push (Name.str `TreeAudit.T19Checks ("c" ++ toString i))
  logInfo m!"Testing {grid.length} grid depths, {batch.length} batch depths, 128 and 1024 table chunks, and 8 structural theorems"
  IndependentAudit.audit (← getEnv) `TreeAudit.one_extra targets 1351
