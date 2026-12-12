import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready408 : ∃ r, Recipe.ready r 408 = true :=
  ⟨⟨531,407,26,25,10000000000000000,1000000000000000,1631,766,767,1427,(fun i => min (i+1) (if i < 13 then 5 else 4)),(fun k => if k=0 then 979284369114878 else if k=1 then 22000000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4050000000000000000)⟩,by decide +kernel⟩

theorem ready412 : ∃ r, Recipe.ready r 412 = true :=
  ⟨⟨536,411,26,25,10000000000000000,1000000000000000,1639,766,767,1426,(fun i => min (i+1) (if i < 13 then 5 else 4)),(fun k => if k=0 then 615671641791045 else if k=1 then 18500000000000000 else if k=2 then 170000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4020000000000000000)⟩,by decide +kernel⟩

theorem ready415 : ∃ r, Recipe.ready r 415 = true :=
  ⟨⟨540,414,26,25,10000000000000000,1000000000000000,1645,766,767,1426,(fun i => min (i+1) (if i < 13 then 5 else 4)),(fun k => if k=0 then 833333333333333 else if k=1 then 21000000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3970000000000000000)⟩,by decide +kernel⟩

theorem ready418 : ∃ r, Recipe.ready r 418 = true :=
  ⟨⟨544,417,26,25,10000000000000000,1000000000000000,1635,766,767,1427,(fun i => min (i+1) (if i < 14 then 5 else 4)),(fun k => if k=0 then 1102941176470588 else if k=1 then 24000000000000000 else if k=2 then 210000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3930000000000000000)⟩,by decide +kernel⟩

theorem ready422 : ∃ r, Recipe.ready r 422 = true :=
  ⟨⟨549,421,26,26,10000000000000000,1000000000000000,1619,766,767,1426,(fun i => min (i+1) (if i < 14 then 5 else 4)),(fun k => if k=0 then 728597449908925 else if k=1 then 20000000000000000 else if k=2 then 180000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4050000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
