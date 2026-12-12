import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready425 : ∃ r, Recipe.ready r 425 = true :=
  ⟨⟨553,424,26,26,10000000000000000,1000000000000000,1625,766,767,1426,(fun i => min (i+1) (if i < 14 then 5 else 4)),(fun k => if k=0 then 976491862567812 else if k=1 then 22500000000000000 else if k=2 then 200000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4000000000000000000)⟩,by decide +kernel⟩

theorem ready429 : ∃ r, Recipe.ready r 429 = true :=
  ⟨⟨558,428,26,26,10000000000000000,1000000000000000,1611,767,768,1425,(fun i => min (i+1) (if i < 15 then 5 else 4)),(fun k => if k=0 then 627240143369176 else if k=1 then 19500000000000000 else if k=2 then 170000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3970000000000000000)⟩,by decide +kernel⟩

theorem ready432 : ∃ r, Recipe.ready r 432 = true :=
  ⟨⟨562,431,26,26,10000000000000000,1000000000000000,1622,766,767,1426,(fun i => min (i+1) (if i < 15 then 5 else 4)),(fun k => if k=0 then 836298932384342 else if k=1 then 22000000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3930000000000000000)⟩,by decide +kernel⟩

theorem ready435 : ∃ r, Recipe.ready r 435 = true :=
  ⟨⟨566,434,26,26,10000000000000000,1000000000000000,1628,766,767,1426,(fun i => min (i+1) (if i < 15 then 5 else 4)),(fun k => if k=0 then 1095406360424028 else if k=1 then 24500000000000000 else if k=2 then 210000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3880000000000000000)⟩,by decide +kernel⟩

theorem ready439 : ∃ r, Recipe.ready r 439 = true :=
  ⟨⟨571,438,26,27,10000000000000000,1000000000000000,1608,767,768,1426,(fun i => min (i+1) (if i < 15 then 5 else 4)),(fun k => if k=0 then 735551663747811 else if k=1 then 20500000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4000000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
