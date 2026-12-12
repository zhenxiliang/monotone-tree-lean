import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready323 : ∃ r, Recipe.ready r 323 = true :=
  ⟨⟨421,322,26,20,10000000000000000,1000000000000000,1688,764,765,1430,(fun i => min (i+1) (if i < 6 then 5 else 4)),(fun k => if k=0 then 950118764845606 else if k=1 then 18500000000000000 else if k=2 then 160000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3670000000000000000)⟩,by decide +kernel⟩

theorem ready327 : ∃ r, Recipe.ready r 327 = true :=
  ⟨⟨426,326,26,20,10000000000000000,1000000000000000,1695,765,766,1428,(fun i => min (i+1) (if i < 6 then 5 else 4)),(fun k => if k=0 then 586854460093897 else if k=1 then 15500000000000000 else if k=2 then 140000000000000000 else if k=3 then 460000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3640000000000000000)⟩,by decide +kernel⟩

theorem ready330 : ∃ r, Recipe.ready r 330 = true :=
  ⟨⟨430,329,26,20,10000000000000000,1000000000000000,1690,765,766,1429,(fun i => min (i+1) (if i < 7 then 5 else 4)),(fun k => if k=0 then 837209302325581 else if k=1 then 17500000000000000 else if k=2 then 160000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3920000000000000000)⟩,by decide +kernel⟩

theorem ready334 : ∃ r, Recipe.ready r 334 = true :=
  ⟨⟨435,333,26,20,10000000000000000,1000000000000000,1703,765,766,1428,(fun i => min (i+1) (if i < 7 then 5 else 4)),(fun k => if k=0 then 459770114942529 else if k=1 then 15000000000000000 else if k=2 then 140000000000000000 else if k=3 then 450000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3880000000000000000)⟩,by decide +kernel⟩

theorem ready337 : ∃ r, Recipe.ready r 337 = true :=
  ⟨⟨439,336,26,21,10000000000000000,1000000000000000,1673,765,766,1428,(fun i => min (i+1) (if i < 7 then 5 else 4)),(fun k => if k=0 then 706150341685649 else if k=1 then 17000000000000000 else if k=2 then 150000000000000000 else if k=3 then 490000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3840000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
