import TreeAudit.Small
import TreeAudit.Extra13
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Small
open TreeAudit.Cutoffs
set_option maxHeartbeats 4000000
theorem E14 : Embeds 14 20 := (Join.embeds_add tree1 tree13)
theorem N14 : threshold 14 = 19 := test 14 19 (by decide) (by decide +kernel) (by decide +kernel)
theorem one14 : dimension 14 ≤ threshold 14 + 1 := by rw [N14]; exact (dimension_le E14).trans (by decide)
theorem E15 : Embeds 15 21 := (Join.embeds_add tree2 tree13)
theorem N15 : threshold 15 = 21 := test 15 21 (by decide) (by decide +kernel) (by decide +kernel)
theorem D15 : dimension 15 = 21 := Nat.le_antisymm (dimension_le E15) (N15 ▸ lower_bound 15)
theorem one15 : dimension 15 ≤ threshold 15 + 1 := by rw [N15]; exact (dimension_le E15).trans (by decide)
theorem E16 : Embeds 16 23 := (Join.embeds_add tree1 (Join.embeds_add tree2 tree13))
theorem N16 : threshold 16 = 22 := test 16 22 (by decide) (by decide +kernel) (by decide +kernel)
theorem one16 : dimension 16 ≤ threshold 16 + 1 := by rw [N16]; exact (dimension_le E16).trans (by decide)
theorem E17 : Embeds 17 24 := (Join.embeds_add tree2 (Join.embeds_add tree2 tree13))
theorem N17 : threshold 17 = 23 := test 17 23 (by decide) (by decide +kernel) (by decide +kernel)
theorem one17 : dimension 17 ≤ threshold 17 + 1 := by rw [N17]; exact (dimension_le E17).trans (by decide)
theorem E18 : Embeds 18 26 := (Join.embeds_add tree1 (Join.embeds_add tree2 (Join.embeds_add tree2 tree13)))
theorem N18 : threshold 18 = 25 := test 18 25 (by decide) (by decide +kernel) (by decide +kernel)
theorem one18 : dimension 18 ≤ threshold 18 + 1 := by rw [N18]; exact (dimension_le E18).trans (by decide)
theorem E19 : Embeds 19 27 := (Join.embeds_add tree2 (Join.embeds_add tree2 (Join.embeds_add tree2 tree13)))
theorem N19 : threshold 19 = 26 := test 19 26 (by decide) (by decide +kernel) (by decide +kernel)
theorem one19 : dimension 19 ≤ threshold 19 + 1 := by rw [N19]; exact (dimension_le E19).trans (by decide)
theorem E20 : Embeds 20 28 := (Join.embeds_add tree7 tree13)
theorem N20 : threshold 20 = 27 := test 20 27 (by decide) (by decide +kernel) (by decide +kernel)
theorem one20 : dimension 20 ≤ threshold 20 + 1 := by rw [N20]; exact (dimension_le E20).trans (by decide)
theorem E21 : Embeds 21 30 := (Join.embeds_add tree1 (Join.embeds_add tree7 tree13))
theorem N21 : threshold 21 = 29 := test 21 29 (by decide) (by decide +kernel) (by decide +kernel)
theorem one21 : dimension 21 ≤ threshold 21 + 1 := by rw [N21]; exact (dimension_le E21).trans (by decide)
theorem E22 : Embeds 22 31 := (Join.embeds_add tree2 (Join.embeds_add tree7 tree13))
theorem N22 : threshold 22 = 30 := test 22 30 (by decide) (by decide +kernel) (by decide +kernel)
theorem one22 : dimension 22 ≤ threshold 22 + 1 := by rw [N22]; exact (dimension_le E22).trans (by decide)
theorem E23 : Embeds 23 32 := (Join.embeds_add tree10 tree13)
theorem N23 : threshold 23 = 31 := test 23 31 (by decide) (by decide +kernel) (by decide +kernel)
theorem one23 : dimension 23 ≤ threshold 23 + 1 := by rw [N23]; exact (dimension_le E23).trans (by decide)
theorem E24 : Embeds 24 34 := (Join.embeds_add tree1 (Join.embeds_add tree10 tree13))
theorem N24 : threshold 24 = 33 := test 24 33 (by decide) (by decide +kernel) (by decide +kernel)
theorem one24 : dimension 24 ≤ threshold 24 + 1 := by rw [N24]; exact (dimension_le E24).trans (by decide)
theorem E25 : Embeds 25 35 := (Join.embeds_add tree2 (Join.embeds_add tree10 tree13))
theorem N25 : threshold 25 = 34 := test 25 34 (by decide) (by decide +kernel) (by decide +kernel)
theorem one25 : dimension 25 ≤ threshold 25 + 1 := by rw [N25]; exact (dimension_le E25).trans (by decide)
theorem E26 : Embeds 26 36 := (Join.embeds_add tree13 tree13)
theorem N26 : threshold 26 = 35 := test 26 35 (by decide) (by decide +kernel) (by decide +kernel)
theorem one26 : dimension 26 ≤ threshold 26 + 1 := by rw [N26]; exact (dimension_le E26).trans (by decide)
theorem E28 : Embeds 28 39 := (Join.embeds_add tree2 (Join.embeds_add tree13 tree13))
theorem N28 : threshold 28 = 38 := test 28 38 (by decide) (by decide +kernel) (by decide +kernel)
theorem one28 : dimension 28 ≤ threshold 28 + 1 := by rw [N28]; exact (dimension_le E28).trans (by decide)
theorem through26 (d : ℕ) (hd : 1 ≤ d) (hmax : d ≤ 26) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine ⟨lower_bound d,?_⟩
  interval_cases d
  · rw [D1,N1]; decide
  · rw [D2,N2]; decide
  · rw [D3,N3]; decide
  · rw [D4,N4]; decide
  · rw [D5,N5]; decide
  · rw [D6,N6]; decide
  · rw [D7,N7]; decide
  · rw [D8,N8]; decide
  · rw [D9,N9]; decide
  · rw [D10,N10]; decide
  · rw [D11,N11]; decide
  · rw [D12,N12]; decide
  · rw [D13,N13]; decide
  · exact one14
  · exact one15
  · exact one16
  · exact one17
  · exact one18
  · exact one19
  · exact one20
  · exact one21
  · exact one22
  · exact one23
  · exact one24
  · exact one25
  · exact one26
end TreeAudit.Small
