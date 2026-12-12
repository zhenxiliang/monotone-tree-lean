import TreeAudit.Window

/-! Linear-time evaluation of all successive counting thresholds. Each new
threshold is one or two larger. The recurrence keeps the boundary binomial
coefficient and the tail, not an array of Pascal rows. -/
namespace TreeAudit.Sweep
open Finset Asymptotic
variable {n d : ℕ}

theorem pascal (n d : ℕ) : G (n+1) (d+1) = G n d + G n (d+1) := by
  have eq : G (n+1) (d+1) = ∑ i ∈ Icc d n, (n.choose i+n.choose (i+1)) := by
    symm
    refine sum_bij' (fun k _ => k+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_Icc] at ha;rw [mem_Icc];dsimp;omega
    · intro a ha; simp only [mem_Icc] at ha;rw [mem_Icc];dsimp;omega
    · intro a _; simp
    · intro a ha; simp only [mem_Icc] at ha;dsimp;omega
    · intro a _; exact (Nat.choose_succ_succ n a).symm
  rw [eq,sum_add_distrib]
  congr 1
  have aux : ∑ i ∈ Icc d n, n.choose (i+1) = ∑ i ∈ Icc (d+1) (n+1), n.choose i := by
    refine sum_bij' (fun k _ => k+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_Icc] at ha;rw [mem_Icc];dsimp;omega
    · intro a ha; simp only [mem_Icc] at ha;rw [mem_Icc];dsimp;omega
    · intro a _;simp
    · intro a ha;simp only [mem_Icc] at ha;dsimp;omega
    · intros;rfl
  rw [aux]
  rcases le_or_gt d n with h|h
  · rw [sum_Icc_succ_top (by omega), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),add_zero]
    rfl
  simp [G,Icc_eq_empty_of_lt (show n<d+1 by omega),Icc_eq_empty_of_lt (show n+1<d+1 by omega)]

theorem growth (d : ℕ) : threshold d < threshold (d+1) := by
  have h := threshold_spec (d+1)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show threshold (d+1) ≠ 0 by omega)
  rw [hm,pascal,pow_succ] at h
  have htail := tail_split (show d≤m by omega)
  rw [hm]
  exact Nat.lt_succ_of_le (threshold_min (by omega) (by omega))

theorem growth_le (d : ℕ) : threshold (d+1) ≤ threshold d+2 := by
  have h := threshold_spec d
  refine threshold_min (by omega) ?_
  rw [pow_succ,pascal,pascal]
  have he : G (threshold d) d ≤ G (threshold d+1) d := Cutoffs.grows d (Nat.le_succ _)
  omega

theorem nextN (d : ℕ) :
    threshold (d+1) = if 2^(d+1) ≤ G (threshold d+1) (d+1)
      then threshold d+1 else threshold d+2 := by
  have a := growth d
  have b := growth_le d
  have h := threshold_spec d
  split
  · rename_i c
    exact Nat.le_antisymm (threshold_min (by omega) c) a
  · rename_i c
    have hneq : threshold (d+1) ≠ threshold d+1 := by
      intro he;exact c (he ▸ (threshold_spec (d+1)).2)
    omega

structure Entry where
  dim : ℕ
  edge : ℕ
  tail : ℕ
deriving DecidableEq

def step (d : ℕ) (u : Entry) : Entry :=
  let t := 2*u.tail-u.edge
  if 2^(d+1) ≤ t then
    ⟨u.dim+1,(u.dim+1)*u.edge/(d+1),t⟩
  else
    let a := u.edge*(u.dim+1)/(u.dim+1-d)
    ⟨u.dim+2,(u.dim+2)*a/(d+1),2*t+a⟩

def scan : ℕ → Entry
  | 0 => ⟨0,1,1⟩
  | k+1 => step k (scan k)

theorem correct (d : ℕ) : scan d =
    ⟨threshold d,(threshold d).choose d,G (threshold d) d⟩ := by
  induction d with
  | zero =>
    have hn := threshold_min (d:=0) (n:=0) le_rfl (by simp [G])
    rw [Nat.eq_zero_of_le_zero hn];simp [scan,G]
  | succ d ih =>
    let n := threshold d
    have hd := (threshold_spec d).1
    have first : 2*G n d - n.choose d = G (n+1) (d+1) := by
      rw [pascal]
      have := tail_split (show d≤n from hd)
      omega
    have normal (k : ℕ) : (k+1)*k.choose d/(d+1)=(k+1).choose (d+1) :=
      Nat.div_eq_of_eq_mul_left (by omega) (Nat.succ_mul_choose_eq k d)
    have other : n.choose d*(n+1)/(n+1-d)=(n+1).choose d :=
      Nat.div_eq_of_eq_mul_left (by unfold n;omega) (Nat.choose_mul_succ_eq n d)
    unfold n at first other
    rw [scan,ih,nextN]
    simp only [step, first, normal,other,normal (threshold d+1)]
    split
    · rfl
    · have g : 2*G (n+1) (d+1)+(n+1).choose d = G (n+2) (d+1) := by
        rw [pascal (n+1) d,tail_split (show d≤n+1 by unfold n;omega)]
        omega
      unfold n at g;rw [g]

theorem dim (d : ℕ) : (scan d).dim = threshold d := by rw [correct]

theorem two_steps (d : ℕ) : threshold d + 2 ≤ threshold (d+2) := by
  have h := growth d
  have h2 : threshold (d+1) < threshold (d+2) := growth (d+1)
  omega
end TreeAudit.Sweep
