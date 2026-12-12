import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready340 : ∃ r, Recipe.ready r 340 = true :=
  ⟨⟨443,339,26,21,10000000000000000,1000000000000000,1682,765,766,1429,(fun i => min (i+1) (if i < 7 then 5 else 4)),(fun k => if k=0 then 970654627539503 else if k=1 then 19000000000000000 else if k=2 then 170000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3960000000000000000)⟩,by decide +kernel⟩

theorem ready344 : ∃ r, Recipe.ready r 344 = true :=
  ⟨⟨448,343,26,21,10000000000000000,1000000000000000,1679,765,766,1428,(fun i => min (i+1) (if i < 8 then 5 else 4)),(fun k => if k=0 then 602678571428572 else if k=1 then 16500000000000000 else if k=2 then 150000000000000000 else if k=3 then 480000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4090000000000000000)⟩,by decide +kernel⟩

theorem ready347 : ∃ r, Recipe.ready r 347 = true :=
  ⟨⟨452,346,26,21,10000000000000000,1000000000000000,1688,765,766,1428,(fun i => min (i+1) (if i < 8 then 5 else 4)),(fun k => if k=0 then 840707964601770 else if k=1 then 18500000000000000 else if k=2 then 160000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4210000000000000000)⟩,by decide +kernel⟩

theorem ready350 : ∃ r, Recipe.ready r 350 = true :=
  ⟨⟨456,349,26,21,10000000000000000,1000000000000000,1697,765,766,1429,(fun i => min (i+1) (if i < 8 then 5 else 4)),(fun k => if k=0 then 1096491228070175 else if k=1 then 20500000000000000 else if k=2 then 180000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4140000000000000000)⟩,by decide +kernel⟩

theorem ready354 : ∃ r, Recipe.ready r 354 = true :=
  ⟨⟨461,353,26,22,10000000000000000,1000000000000000,1672,765,766,1428,(fun i => min (i+1) (if i < 8 then 5 else 4)),(fun k => if k=0 then 715835140997831 else if k=1 then 17500000000000000 else if k=2 then 160000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 4130000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
