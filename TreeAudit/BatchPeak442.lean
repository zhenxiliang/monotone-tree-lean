import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready442 : ∃ r, Recipe.ready r 442 = true :=
  ⟨⟨575,441,26,27,10000000000000000,1000000000000000,1603,766,767,1426,(fun i => min (i+1) (if i < 16 then 5 else 4)),(fun k => if k=0 then 973913043478261 else if k=1 then 23500000000000000 else if k=2 then 200000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3960000000000000000)⟩,by decide +kernel⟩

theorem ready446 : ∃ r, Recipe.ready r 446 = true :=
  ⟨⟨580,445,26,27,10000000000000000,1000000000000000,1605,767,768,1425,(fun i => min (i+1) (if i < 16 then 5 else 4)),(fun k => if k=0 then 620689655172414 else if k=1 then 20000000000000000 else if k=2 then 180000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3930000000000000000)⟩,by decide +kernel⟩

theorem ready449 : ∃ r, Recipe.ready r 449 = true :=
  ⟨⟨584,448,26,27,10000000000000000,1000000000000000,1610,767,768,1426,(fun i => min (i+1) (if i < 16 then 5 else 4)),(fun k => if k=0 then 839041095890411 else if k=1 then 22500000000000000 else if k=2 then 200000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3880000000000000000)⟩,by decide +kernel⟩

theorem ready452 : ∃ r, Recipe.ready r 452 = true :=
  ⟨⟨588,451,26,27,10000000000000000,1000000000000000,1615,767,768,1426,(fun i => min (i+1) (if i < 16 then 5 else 4)),(fun k => if k=0 then 1088435374149660 else if k=1 then 25000000000000000 else if k=2 then 220000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3840000000000000000)⟩,by decide +kernel⟩

theorem ready456 : ∃ r, Recipe.ready r 456 = true :=
  ⟨⟨593,455,26,28,10000000000000000,1000000000000000,1586,767,768,1425,(fun i => min (i+1) (if i < 17 then 5 else 4)),(fun k => if k=0 then 725126475548061 else if k=1 then 21500000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3960000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
