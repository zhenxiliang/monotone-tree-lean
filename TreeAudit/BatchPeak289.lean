import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready289 : ∃ r, Recipe.ready r 289 = true :=
  ⟨⟨377,288,26,18,10000000000000000,1000000000000000,1721,763,764,1431,(fun i => min (i+1) (if i < 25 then 4 else 3)),(fun k => if k=0 then 901856763925729 else if k=1 then 16500000000000000 else if k=2 then 150000000000000000 else if k=3 then 440000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3080000000000000000)⟩,by decide +kernel⟩

theorem ready293 : ∃ r, Recipe.ready r 293 = true :=
  ⟨⟨382,292,26,18,10000000000000000,1000000000000000,1696,764,765,1430,(fun i => min (i+1) (if i < 26 then 4 else 3)),(fun k => if k=0 then 549738219895288 else if k=1 then 14000000000000000 else if k=2 then 130000000000000000 else if k=3 then 410000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3210000000000000000)⟩,by decide +kernel⟩

theorem ready296 : ∃ r, Recipe.ready r 296 = true :=
  ⟨⟨386,295,26,18,10000000000000000,1000000000000000,1709,764,765,1430,(fun i => min (i+1) (if i < 26 then 4 else 3)),(fun k => if k=0 then 777202072538860 else if k=1 then 16000000000000000 else if k=2 then 150000000000000000 else if k=3 then 450000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3330000000000000000)⟩,by decide +kernel⟩

theorem ready300 : ∃ r, Recipe.ready r 300 = true :=
  ⟨⟨391,299,26,18,10000000000000000,1000000000000000,1725,764,765,1429,(fun i => min (i+1) (if i < 26 then 4 else 3)),(fun k => if k=0 then 434782608695652 else if k=1 then 13500000000000000 else if k=2 then 130000000000000000 else if k=3 then 410000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3300000000000000000)⟩,by decide +kernel⟩

theorem ready303 : ∃ r, Recipe.ready r 303 = true :=
  ⟨⟨395,302,26,19,10000000000000000,1000000000000000,1685,764,765,1430,(fun i => min (i+1) (if i < 26 then 4 else 3)),(fun k => if k=0 then 683544303797468 else if k=1 then 15500000000000000 else if k=2 then 140000000000000000 else if k=3 then 440000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3270000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
