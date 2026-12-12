import TreeAudit.SpectralRatio
import TreeAudit.FeesProgram
import TreeAudit.Refined

/-! Exact finite prefix initialization and its interface to Refined.Data.
    Width indices are zero-based; D is indexed by actual tree depth. -/
open Finset hiding val
open TreeAudit.PsiFixed TreeAudit.SpectralFixed
namespace TreeAudit.PlanFixed

structure ExternalInit (p : Program) where
  q : ℕ → ℕ
  milli : ℕ
  D : ℕ → ℕ
  R0 : ℕ

namespace ExternalInit
variable {p : Program} (e : ExternalInit p)
def mN (p : Program) := (2*p.stop)^p.start
def mD (p : Program) := p.n^p.start
def fN := num p.n p.stop p.start p.ell e.q
def fD := den p.n p.start p.ell e.q
def topOK (p : Program) (milli R0 fN fD : ℕ) : Bool :=
  decide (p.Q*(mN p*milli*fD + fN*mD p*1000) ≤ R0*mD p*1000*fD)
def capOK (p : Program) (milli D fN fD i : ℕ) : Bool :=
  let a := HallFixed.bin (p.n-p.start) (i-p.start)
  let b := HallFixed.bin (p.stop-p.start) (i-p.start)
  decide (0 < D ∧ (p.Q*2^p.start*mD p*1000 ≤ D*mN p*milli ∨
    p.Q*(a+b)*fN*mD p*1000 ≤ D*2*b*fD*mN p*milli))

def ok : Bool :=
  decide (0 < p.stop ∧ 0 < p.ell ∧ 0 < e.milli ∧ 2*p.start ≤ p.n ∧
    LogFixed.total (width e.q) p.start ≤ p.n) &&
  HallFixed.all (fun i => decide (0 < e.q i ∧ e.q i ≤ i+1)) p.start &&
  topOK p e.milli e.R0 e.fN e.fD &&
  HallFixed.all (fun i => if i<p.start then true else
    capOK p e.milli (e.D i) e.fN e.fD i) (p.stop+1)

noncomputable section

theorem header (hok : e.ok=true) :
    0 < p.stop ∧ 0 < p.ell ∧ 0 < e.milli ∧ 2*p.start ≤ p.n ∧
    LogFixed.total (width e.q) p.start ≤ p.n := by
  simp only [ok,Bool.and_eq_true] at hok
  exact of_decide_eq_true hok.1.1.1

theorem widths_ok (hok : e.ok=true) :
    ∀ i : Fin p.start, 0 < widths p.start e.q i ∧ widths p.start e.q i ≤ i.val+1 := by
  simp only [ok,Bool.and_eq_true] at hok
  exact fun i => of_decide_eq_true (HallFixed.all_spec _ _ hok.1.1.2 i.val i.isLt)

theorem space (hok : e.ok=true) :
    ∑ i : Fin p.start, 2^(widths p.start e.q i) ≤ p.n := by
  have h := (e.header hok).2.2.2.2
  rw [total_fin] at h
  exact h

def M (p : Program) : ℝ := (mN p:ℝ)/mD p
def δ : ℝ := (e.milli:ℝ)/1000
def bound : ℝ := (e.fN:ℝ)/e.fD
def dir (i : ℕ) := val p.Q (e.D i)

theorem M_eq (p : Program) : M p = (2*((p.stop:ℝ)/p.n))^p.start := by
  unfold M mN mD
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,← div_pow,mul_div_assoc]

theorem mN_pos (hok : e.ok=true) : 0 < mN p :=
  pow_pos (Nat.mul_pos (by decide) (e.header hok).1) _

theorem mD_pos (hp : p.checked=true) : 0 < mD p := by
  have := (Program.header (Program.validPlan hp)).2.2.1
  exact pow_pos (by omega) _

theorem fD_pos (hok : e.ok=true) : 0 < e.fD := den_pos (e.header hok).2.2.2.1 _ _

theorem δ_pos (hok : e.ok=true) : 0 < e.δ :=
  div_pos (Nat.cast_pos.mpr (e.header hok).2.2.1) (by norm_num)

theorem M_pos (hp : p.checked=true) (hok : e.ok=true) : 0 < M p :=
  div_pos (Nat.cast_pos.mpr (e.mN_pos hok)) (Nat.cast_pos.mpr (mD_pos hp))

theorem bound_exact (hok : e.ok=true) :
    Prefix.spectral p.n p.stop p.ell (widths p.start e.q) = e.bound :=
  spectral_ratio (e.header hok).2.2.2.1 _ _ _

theorem raw_cost_bound (hp : p.checked=true) (hok : e.ok=true) :
    M p * e.δ + e.bound ≤ val p.Q e.R0 := by
  have hpQ : 0 < (p.Q:ℝ) := Nat.cast_pos.mpr (Program.header (Program.validPlan hp)).1
  have hmd : 0 < (mD p:ℝ) := Nat.cast_pos.mpr (mD_pos hp)
  have hfd : 0 < (e.fD:ℝ) := Nat.cast_pos.mpr (e.fD_pos hok)
  have hh := hok
  simp only [ok,Bool.and_eq_true,topOK,decide_eq_true_eq] at hh
  have h : (p.Q:ℝ)*(mN p*e.milli*e.fD + (e.fN:ℝ)*mD p*1000)
      ≤ e.R0*(mD p:ℝ)*1000*e.fD := by exact_mod_cast hh.1.2
  unfold M δ bound val
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [h]

theorem cap_valid (hok : e.ok=true) (i : ℕ) (hl : p.start ≤ i) (hi : i ≤ p.stop) :
    0 < e.D i ∧ (p.Q*2^p.start*mD p*1000 ≤ e.D i*mN p*e.milli ∨
      p.Q*((p.n-p.start).choose (i-p.start)+(p.stop-p.start).choose (i-p.start))*
        e.fN*mD p*1000 ≤ e.D i*2*(p.stop-p.start).choose (i-p.start)*e.fD*mN p*e.milli) := by
  simp only [ok,Bool.and_eq_true] at hok
  have h := HallFixed.all_spec _ _ hok.2 i (Nat.lt_succ_of_le hi)
  simpa only [if_neg (not_lt.mpr hl),capOK,HallFixed.bin_eq,decide_eq_true_eq] using h

theorem admissible (hp : p.checked=true) (hok : e.ok=true) :
    PrefixBridge.Admissible p.n p.start p.stop e.δ (M p) e.bound e.dir := by
  have hpQ : 0 < (p.Q:ℝ) := Nat.cast_pos.mpr (Program.header (Program.validPlan hp)).1
  have hm : 0 < (e.milli:ℝ) := Nat.cast_pos.mpr (e.header hok).2.2.1
  have hmn : 0 < (mN p:ℝ) := Nat.cast_pos.mpr (e.mN_pos hok)
  have hmd : 0 < (mD p:ℝ) := Nat.cast_pos.mpr (mD_pos hp)
  have hfd : 0 < (e.fD:ℝ) := Nat.cast_pos.mpr (e.fD_pos hok)
  constructor
  · exact fun i hl hi => div_pos (Nat.cast_pos.mpr (e.cap_valid hok i hl hi).1) hpQ
  · intro i hl hi
    have hB : 0 < (((p.stop-p.start).choose (i-p.start)):ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hi _))
    unfold PrefixBridge.ceiling
    rw [div_le_iff₀ (e.δ_pos hok)]
    rcases (e.cap_valid hok i hl hi).2 with H|H
    · apply (min_le_left _ _).trans
      have h : (p.Q:ℝ)*2^p.start*mD p*1000 ≤ (e.D i:ℝ)*mN p*e.milli := by exact_mod_cast H
      unfold M dir val δ
      field_simp
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [h]
    · apply (min_le_right _ _).trans
      have h : (p.Q:ℝ)*(((p.n-p.start).choose (i-p.start):ℝ) +
          (p.stop-p.start).choose (i-p.start))*e.fN*mD p*1000 ≤
            (e.D i:ℝ)*2*(p.stop-p.start).choose (i-p.start)*e.fD*mN p*e.milli := by
        exact_mod_cast H
      unfold Forced.xi M dir val δ bound
      field_simp
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [h]

def data (hp : p.checked=true) (hok : e.ok=true) :
    Refined.Data (Program.plan (Program.validPlan hp)) where
  ell := p.ell
  δ := e.δ
  M := M p
  bound := e.bound
  D := e.dir
  hd := e.δ_pos hok
  hm := e.M_pos hp hok
  hb := by unfold bound;positivity
  admissible := e.admissible hp hok
  room := fun _ hl ht => Program.plan_room (Program.validPlan hp) hl ht

theorem initial (hp : p.checked=true) (hok : e.ok=true) :
    Prefix.spectral p.n p.stop (e.data hp hok).ell (widths p.start e.q) =
      (e.data hp hok).bound := e.bound_exact hok

theorem cost_bound (hp : p.checked=true) (hok : e.ok=true) :
    (e.data hp hok).M*(e.data hp hok).δ+(e.data hp hok).bound ≤ val p.Q e.R0 :=
  e.raw_cost_bound hp hok

end
end ExternalInit
end TreeAudit.PlanFixed
