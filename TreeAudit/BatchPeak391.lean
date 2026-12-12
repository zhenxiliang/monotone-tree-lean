import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready391 : ∃ r, Recipe.ready r 391 = true :=
  ⟨⟨509,390,26,24,10000000000000000,1000000000000000,1652,766,767,1427,(fun i => min (i+1) (if i < 11 then 5 else 4)),(fun k => if k=0 then 982318271119843 else if k=1 then 21500000000000000 else if k=2 then 190000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4110000000000000000)⟩,by decide +kernel⟩

theorem ready395 : ∃ r, Recipe.ready r 395 = true :=
  ⟨⟨514,394,26,24,10000000000000000,1000000000000000,1645,766,767,1426,(fun i => min (i+1) (if i < 12 then 5 else 4)),(fun k => if k=0 then 603112840466926 else if k=1 then 18000000000000000 else if k=2 then 160000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4080000000000000000)⟩,by decide +kernel⟩

theorem ready398 : ∃ r, Recipe.ready r 398 = true :=
  ⟨⟨518,397,26,24,10000000000000000,1000000000000000,1651,766,767,1427,(fun i => min (i+1) (if i < 12 then 5 else 4)),(fun k => if k=0 then 849420849420849 else if k=1 then 20500000000000000 else if k=2 then 180000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4020000000000000000)⟩,by decide +kernel⟩

theorem ready401 : ∃ r, Recipe.ready r 401 = true :=
  ⟨⟨522,400,26,24,10000000000000000,1000000000000000,1658,766,767,1427,(fun i => min (i+1) (if i < 12 then 5 else 4)),(fun k => if k=0 then 1091954022988506 else if k=1 then 23000000000000000 else if k=2 then 200000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3970000000000000000)⟩,by decide +kernel⟩

theorem ready405 : ∃ r, Recipe.ready r 405 = true :=
  ⟨⟨527,404,26,25,10000000000000000,1000000000000000,1625,766,767,1426,(fun i => min (i+1) (if i < 13 then 5 else 4)),(fun k => if k=0 then 740037950664137 else if k=1 then 19500000000000000 else if k=2 then 180000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4110000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
