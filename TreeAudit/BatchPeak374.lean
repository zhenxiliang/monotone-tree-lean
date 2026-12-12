import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready374 : ∃ r, Recipe.ready r 374 = true :=
  ⟨⟨487,373,26,23,10000000000000000,1000000000000000,1662,765,766,1428,(fun i => min (i+1) (if i < 10 then 5 else 4)),(fun k => if k=0 then 965092402464066 else if k=1 then 20500000000000000 else if k=2 then 180000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4170000000000000000)⟩,by decide +kernel⟩

theorem ready378 : ∃ r, Recipe.ready r 378 = true :=
  ⟨⟨492,377,26,23,10000000000000000,1000000000000000,1666,766,767,1427,(fun i => min (i+1) (if i < 10 then 5 else 4)),(fun k => if k=0 then 609756097560976 else if k=1 then 17500000000000000 else if k=2 then 160000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4140000000000000000)⟩,by decide +kernel⟩

theorem ready381 : ∃ r, Recipe.ready r 381 = true :=
  ⟨⟨496,380,26,23,10000000000000000,1000000000000000,1657,766,767,1427,(fun i => min (i+1) (if i < 11 then 5 else 4)),(fun k => if k=0 then 846774193548387 else if k=1 then 20000000000000000 else if k=2 then 180000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4080000000000000000)⟩,by decide +kernel⟩

theorem ready384 : ∃ r, Recipe.ready r 384 = true :=
  ⟨⟨500,383,26,23,10000000000000000,1000000000000000,1660,766,766,1428,(fun i => min (i+1) (if i < 11 then 5 else 4)),(fun k => if k=0 then 1100000000000000 else if k=1 then 22500000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4020000000000000000)⟩,by decide +kernel⟩

theorem ready388 : ∃ r, Recipe.ready r 388 = true :=
  ⟨⟨505,387,26,24,10000000000000000,1000000000000000,1645,766,767,1427,(fun i => min (i+1) (if i < 11 then 5 else 4)),(fun k => if k=0 then 732673267326733 else if k=1 then 19000000000000000 else if k=2 then 170000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4170000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
