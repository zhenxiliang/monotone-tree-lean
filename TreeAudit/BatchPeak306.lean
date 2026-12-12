import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready306 : ∃ r, Recipe.ready r 306 = true :=
  ⟨⟨399,305,26,19,10000000000000000,1000000000000000,1686,764,765,1430,(fun i => min (i+1) (if i < 5 then 5 else 4)),(fun k => if k=0 then 952380952380952 else if k=1 then 17500000000000000 else if k=2 then 160000000000000000 else if k=3 then 470000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3380000000000000000)⟩,by decide +kernel⟩

theorem ready310 : ∃ r, Recipe.ready r 310 = true :=
  ⟨⟨404,309,26,19,10000000000000000,1000000000000000,1700,764,765,1429,(fun i => min (i+1) (if i < 5 then 5 else 4)),(fun k => if k=0 then 569306930693069 else if k=1 then 15000000000000000 else if k=2 then 140000000000000000 else if k=3 then 440000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3510000000000000000)⟩,by decide +kernel⟩

theorem ready313 : ∃ r, Recipe.ready r 313 = true :=
  ⟨⟨408,312,26,19,10000000000000000,1000000000000000,1712,764,765,1430,(fun i => min (i+1) (if i < 5 then 5 else 4)),(fun k => if k=0 then 808823529411765 else if k=1 then 17000000000000000 else if k=2 then 150000000000000000 else if k=3 then 470000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3620000000000000000)⟩,by decide +kernel⟩

theorem ready317 : ∃ r, Recipe.ready r 317 = true :=
  ⟨⟨413,316,26,19,10000000000000000,1000000000000000,1719,765,766,1428,(fun i => min (i+1) (if i < 5 then 5 else 4)),(fun k => if k=0 then 435835351089588 else if k=1 then 14500000000000000 else if k=2 then 130000000000000000 else if k=3 then 430000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3590000000000000000)⟩,by decide +kernel⟩

theorem ready320 : ∃ r, Recipe.ready r 320 = true :=
  ⟨⟨417,319,26,20,10000000000000000,1000000000000000,1677,764,765,1429,(fun i => min (i+1) (if i < 6 then 5 else 4)),(fun k => if k=0 then 695443645083933 else if k=1 then 16500000000000000 else if k=2 then 150000000000000000 else if k=3 then 460000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3560000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
