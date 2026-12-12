import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready357 : ∃ r, Recipe.ready r 357 = true :=
  ⟨⟨465,356,26,22,10000000000000000,1000000000000000,1665,765,766,1428,(fun i => min (i+1) (if i < 9 then 5 else 4)),(fun k => if k=0 then 967741935483871 else if k=1 then 20000000000000000 else if k=2 then 170000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4240000000000000000)⟩,by decide +kernel⟩

theorem ready361 : ∃ r, Recipe.ready r 361 = true :=
  ⟨⟨470,360,26,22,10000000000000000,1000000000000000,1676,765,766,1427,(fun i => min (i+1) (if i < 9 then 5 else 4)),(fun k => if k=0 then 595744680851064 else if k=1 then 17000000000000000 else if k=2 then 150000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4200000000000000000)⟩,by decide +kernel⟩

theorem ready364 : ∃ r, Recipe.ready r 364 = true :=
  ⟨⟨474,363,26,22,10000000000000000,1000000000000000,1684,765,766,1428,(fun i => min (i+1) (if i < 9 then 5 else 4)),(fun k => if k=0 then 822784810126582 else if k=1 then 19000000000000000 else if k=2 then 170000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4140000000000000000)⟩,by decide +kernel⟩

theorem ready367 : ∃ r, Recipe.ready r 367 = true :=
  ⟨⟨478,366,26,22,10000000000000000,1000000000000000,1676,765,766,1428,(fun i => min (i+1) (if i < 10 then 5 else 4)),(fun k => if k=0 then 1108786610878661 else if k=1 then 21500000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4080000000000000000)⟩,by decide +kernel⟩

theorem ready371 : ∃ r, Recipe.ready r 371 = true :=
  ⟨⟨483,370,26,23,10000000000000000,1000000000000000,1648,766,767,1427,(fun i => min (i+1) (if i < 10 then 5 else 4)),(fun k => if k=0 then 724637681159420 else if k=1 then 18500000000000000 else if k=2 then 160000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4230000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
