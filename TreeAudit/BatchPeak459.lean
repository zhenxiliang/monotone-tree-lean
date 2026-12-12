import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready459 : ∃ r, Recipe.ready r 459 = true :=
  ⟨⟨597,458,26,28,10000000000000000,1000000000000000,1591,767,768,1426,(fun i => min (i+1) (if i < 17 then 5 else 4)),(fun k => if k=0 then 971524288107203 else if k=1 then 24000000000000000 else if k=2 then 210000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3910000000000000000)⟩,by decide +kernel⟩

theorem ready462 : ∃ r, Recipe.ready r 462 = true :=
  ⟨⟨601,461,26,28,10000000000000000,1000000000000000,1596,767,768,1426,(fun i => min (i+1) (if i < 17 then 5 else 4)),(fun k => if k=0 then 1064891846921797 else if k=1 then 27000000000000000 else if k=2 then 230000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3870000000000000000)⟩,by decide +kernel⟩

theorem ready466 : ∃ r, Recipe.ready r 466 = true :=
  ⟨⟨606,465,26,28,10000000000000000,1000000000000000,1587,767,768,1425,(fun i => min (i+1) (if i < 18 then 5 else 4)),(fun k => if k=0 then 841584158415842 else if k=1 then 23000000000000000 else if k=2 then 200000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3840000000000000000)⟩,by decide +kernel⟩

theorem ready469 : ∃ r, Recipe.ready r 469 = true :=
  ⟨⟨610,468,26,28,10000000000000000,1000000000000000,1591,767,768,1426,(fun i => min (i+1) (if i < 18 then 5 else 4)),(fun k => if k=0 then 1049180327868852 else if k=1 then 26000000000000000 else if k=2 then 220000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3800000000000000000)⟩,by decide +kernel⟩

theorem ready473 : ∃ r, Recipe.ready r 473 = true :=
  ⟨⟨615,472,26,29,10000000000000000,1000000000000000,1579,767,768,1425,(fun i => min (i+1) (if i < 18 then 5 else 4)),(fun k => if k=0 then 731707317073171 else if k=1 then 22000000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3910000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
