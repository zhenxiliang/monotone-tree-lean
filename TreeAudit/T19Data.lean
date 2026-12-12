import TreeAudit.T19DataT0
import TreeAudit.T19DataT1
import TreeAudit.T19DataT2
import TreeAudit.T19DataT3
import TreeAudit.T19Dataedge0
import TreeAudit.T19Dataedge1
import TreeAudit.T19Dataedge2
import TreeAudit.T19Dataedge3
import TreeAudit.T19DataS0
import TreeAudit.T19DataJ0
import TreeAudit.T19DataJ1
import TreeAudit.T19DataJ2
import TreeAudit.T19DataJ3
import TreeAudit.T19DataJ4
import TreeAudit.T19DataJ5
import TreeAudit.T19DataJ6
import TreeAudit.T19DataJ7
import TreeAudit.T19DataE0
import TreeAudit.T19DataE1
import TreeAudit.T19DataH0
import TreeAudit.T19DataH1
import TreeAudit.T19DataSx0
import TreeAudit.T19DataJx0
import TreeAudit.T19DataJx1
import TreeAudit.T19DataJx2
import TreeAudit.T19DataJx3

namespace TreeAudit.T19Data
open TreeAudit.Packed
set_option maxRecDepth 16000
set_option maxHeartbeats 50000000
def T (i:ℕ) : ℕ := (if ((i >>> 19) % 2 == 0) then (if ((i >>> 18) % 2 == 0) then (T0 i) else (T1 i)) else (if ((i >>> 18) % 2 == 0) then (T2 i) else (T3 i)))
def edge (i:ℕ) : ℕ := (if ((i >>> 19) % 2 == 0) then (if ((i >>> 18) % 2 == 0) then (edge0 i) else (edge1 i)) else (if ((i >>> 18) % 2 == 0) then (edge2 i) else (edge3 i)))
def S (i:ℕ) : ℕ := (S0 i)
def J (i:ℕ) : ℕ := (if ((i >>> 20) % 2 == 0) then (if ((i >>> 19) % 2 == 0) then (if ((i >>> 18) % 2 == 0) then (J0 i) else (J1 i)) else (if ((i >>> 18) % 2 == 0) then (J2 i) else (J3 i))) else (if ((i >>> 19) % 2 == 0) then (if ((i >>> 18) % 2 == 0) then (J4 i) else (J5 i)) else (if ((i >>> 18) % 2 == 0) then (J6 i) else (J7 i))))
def E (i:ℕ) : ℕ := (if ((i >>> 18) % 2 == 0) then (E0 i) else (E1 i))
def H (i:ℕ) : ℕ := (if ((i >>> 18) % 2 == 0) then (H0 i) else (H1 i))
def Sx (i:ℕ) : ℕ := (Sx0 i)
def Jx (i:ℕ) : ℕ := (if ((i >>> 19) % 2 == 0) then (if ((i >>> 18) % 2 == 0) then (Jx0 i) else (Jx1 i)) else (if ((i >>> 18) % 2 == 0) then (Jx2 i) else (Jx3 i)))

def mix (z : ℕ) :=
  let u := (z*78252413)%134217728
  u ^^^ (u >>> 14)

def raw : BlockCheck.Raw where
  entry := T
  edge := edge
  inv := fun z =>
    let x := mix z
    J (((x >>> 18)+S (x%262144))%2097152)
  ext := fun i => E (i%524288)
  tag := fun i => H (i%524288) == 1
  back := fun z =>
    let x := mix z
    Jx (((x >>> 17)+Sx (x%131072))%1048576)

end TreeAudit.T19Data
