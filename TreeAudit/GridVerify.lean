import TreeAudit.GridCalc
import TreeAudit.MassFixed

/-! A natural-number checker for all terminal intervals. The cuts need not
be equally spaced or even monotone. Their endpoints alone imply coverage. -/
namespace TreeAudit.GridCalc
open Finset hiding val
open PsiFixed Refined PlanFixed Route
open scoped Classical

structure Cuts where
  num : ℕ
  den : ℕ
  edge : ℕ → ℕ

def square (m : ℕ) : Cuts where
  num := m
  den := m*m
  edge x := x*x

def Cuts.test (b : Cuts) (w : Inputs) (rate : ℕ) :=
  decide (0 < b.num ∧ 0 < b.den ∧ b.edge 0=0 ∧ b.den ≤ b.edge b.num) &&
  HallFixed.all (fun j => w.accepts (b.edge j) (b.edge (j+1)) b.den rate) b.num

def args (p : Program) (e : ExternalInit p) (t l : ℕ) : Inputs where
  Q := p.Q
  n := p.n
  j := p.start
  t := t
  l := l
  U := p.moment t l
  D := e.D
  mult i := p.mult i t
  direct i := p.direct i (rank t l)
  blend := p.blend e.D

def tests (p : Program) (e : ExternalInit p) (c : ℕ → ℕ → Cuts) (t l : ℕ) : Bool :=
  (c t l).test (args p e t l) (p.rate t l)

variable {n : ℕ} {plan : Route.Plan n} {a : Data plan} {p : Program} {t l : ℕ} {e : ExternalInit p}

theorem covers (b : Cuts) (hd : 0<b.den) (hl : b.edge 0=0)
    (hr : b.den ≤ b.edge b.num) (z : ℝ) (hp : 0<z) (hu : z≤1) :
    ∃ k : Fin b.num, (b.edge k.val:ℝ)/b.den ≤ z ∧ z ≤ (b.edge (k.val+1):ℝ)/b.den := by
  have pos : (0:ℝ) < b.den := Nat.cast_pos.mpr hd
  have feasible : z ≤ (b.edge b.num:ℝ)/b.den :=
    hu.trans ((one_le_div pos).mpr (by exact_mod_cast hr))
  have ex : ∃ k, z ≤ (b.edge k:ℝ)/b.den := ⟨b.num,feasible⟩
  let i := Nat.find ex
  have found : z ≤ (b.edge i:ℝ)/b.den := Nat.find_spec ex
  have ge : i ≤ b.num := Nat.find_min' ex feasible
  have hi : i ≠ 0 := by
    intro hn
    rw [hn,hl,Nat.cast_zero,zero_div] at found
    exact (not_le_of_gt hp) found
  have before : ¬ z ≤ (b.edge (i-1):ℝ)/b.den := Nat.find_min ex (show i - 1 < i by omega)
  refine ⟨⟨i-1,by omega⟩,(lt_of_not_ge before).le,?_⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using found

theorem accepted {w : Inputs} {b : Cuts} {rate : ℕ}
    (ok : w.Valid a) (pass : b.test w rate=true) :
    Nonempty (Grid a w.t w.l (val w.Q w.U) (val w.Q rate)) := by
  obtain ⟨par,all⟩ := Bool.and_eq_true _ _ |>.mp pass
  obtain ⟨_,hd,lo,hi⟩ := of_decide_eq_true par
  refine ⟨⟨b.num,fun k => Inputs.strip ok (b.edge k.val) (b.edge (k.val+1)) b.den hd,
    covers b hd lo hi, val_nn _ _,?_⟩⟩
  intro k
  exact Inputs.fee ok hd (HallFixed.all_spec _ _ all k.val k.isLt)

theorem valid (hp : p.checked=true) (he : e.ok=true)
    (hl : p.start < t) (ht : t ≤ p.stop)
    (mem : l ∈ lengths (Program.plan (Program.validPlan hp)) t) :
    (args p e t l).Valid (e.data hp he) := by
  have hplan := Program.validPlan hp
  have endOK : rank t l ≤ p.stop := by
    by_cases many : 2 ≤ l
    · have h := (Program.marked_iff hplan hl.le ht).mp mem
      rw [Program.marked,if_neg (by omega : l≠0),decide_eq_true_eq] at h
      simpa [rank,many] using h.1
    · simpa [rank,many] using ht
  refine ⟨rfl,rfl,(Program.header hplan).1,hl,endOK,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro i h1 h2
    exact Program.mult_bound hp h1.le (le_of_lt h2) ht
  · intro i h1 h2
    exact Program.direct_bound hp h1.le (le_trans (le_of_lt h2)
      (show t ≤ rank t l from Nat.le_add_right _ _)) endOK
  · intro i h1 h2 r hr
    have h3 : i < p.stop := lt_of_lt_of_le h2 ht
    have hd := (e.cap_valid he (i+1) (Nat.le_succ_of_le h1) h3).1
    exact Program.blend_bound hp hd h3 hr

theorem embed (hp : p.checked = true) (he : e.ok = true)
    (h0 : p.last p.start=0) (hplain : p.repair p.start=false)
    (hm : p.each (p.checkMass e.R0) = true) (c : ℕ → ℕ → Cuts)
    (grids : p.each (tests p e c) = true) :
    Embeds (p.stop+1) p.n := by
  apply Program.embed_of_grids hp e he h0 hplain hm
  intro t ht l hl
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  have good := Program.validPlan hp
  have lt : p.start<t := by
    rcases lo.eq_or_lt with eq|le
    · subst t
      rw [Program.start_empty hp h0 hplain] at hl
      simp at hl
    exact le
  exact accepted (valid hp he lt hi hl) (Program.each_spec good grids lo hi hl)

end TreeAudit.GridCalc
