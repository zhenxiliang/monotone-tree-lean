import TreeAudit.BatchCheck
namespace TreeAudit.Batch
open Recipe
set_option maxHeartbeats 70000000
set_option maxRecDepth 50000

theorem ready476 : ∃ r, Recipe.ready r 476 = true :=
  ⟨⟨619,475,26,29,10000000000000000,1000000000000000,1584,767,768,1425,(fun i => min (i+1) (if i < 18 then 5 else 4)),(fun k => if k=0 then 953150242326333 else if k=1 then 24500000000000000 else if k=2 then 210000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3870000000000000000)⟩,by decide +kernel⟩

theorem ready479 : ∃ r, Recipe.ready r 479 = true :=
  ⟨⟨623,478,26,29,10000000000000000,1000000000000000,1573,767,768,1426,(fun i => min (i+1) (if i < 19 then 5 else 4)),(fun k => if k=0 then 1027287319422151 else if k=1 then 27500000000000000 else if k=2 then 240000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3830000000000000000)⟩,by decide +kernel⟩

theorem ready483 : ∃ r, Recipe.ready r 483 = true :=
  ⟨⟨628,482,26,29,10000000000000000,1000000000000000,1579,767,768,1425,(fun i => min (i+1) (if i < 19 then 5 else 4)),(fun k => if k=0 then 828025477707006 else if k=1 then 23500000000000000 else if k=2 then 210000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3810000000000000000)⟩,by decide +kernel⟩

theorem ready486 : ∃ r, Recipe.ready r 486 = true :=
  ⟨⟨632,485,26,29,10000000000000000,1000000000000000,1583,767,768,1425,(fun i => min (i+1) (if i < 19 then 5 else 4)),(fun k => if k=0 then 1012658227848101 else if k=1 then 26500000000000000 else if k=2 then 230000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3770000000000000000)⟩,by decide +kernel⟩

theorem ready490 : ∃ r, Recipe.ready r 490 = true :=
  ⟨⟨637,489,26,30,10000000000000000,1000000000000000,1572,767,768,1425,(fun i => min (i+1) (if i < 19 then 5 else 4)),(fun k => if k=0 then 722135007849294 else if k=1 then 22500000000000000 else if k=2 then 200000000000000000 else if k=3 then 500000000000000000 else if k=4 then 500000000000000000 else if k=5 then 500000000000000000 else if k=6 then 500000000000000000 else 3870000000000000000)⟩,by decide +kernel⟩
end TreeAudit.Batch
