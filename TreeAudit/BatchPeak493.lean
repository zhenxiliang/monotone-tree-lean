import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready493 : ∃ r, Recipe.ready r 493 = true :=
  ⟨⟨641,492,26,30,10000000000000000,1000000000000000,1561,767,768,1425,(fun i => min (i+1) (if i < 20 then 5 else 4)),(fun k => if k=0 then 951638065522621 else if k=1 then 25500000000000000 else if k=2 then 220000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3830000000000000000)⟩,by decide +kernel⟩

theorem ready496 : ∃ r, Recipe.ready r 496 = true :=
  ⟨⟨645,495,26,30,10000000000000000,1000000000000000,1565,767,768,1425,(fun i => min (i+1) (if i < 20 then 5 else 4)),(fun k => if k=0 then 992248062015504 else if k=1 then 28500000000000000 else if k=2 then 240000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3800000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
