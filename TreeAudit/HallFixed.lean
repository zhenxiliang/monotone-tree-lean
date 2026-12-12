import TreeAudit.FeeFixed

/-! Kernel-computable Hall filters and lower gains. No real logarithm,
    fractional power, or real-valued minimum occurs in the checks. -/
open Finset hiding val
open TreeAudit.PsiFixed TreeAudit.FeeFixed TreeAudit.LogFixed TreeAudit.Candidate
namespace TreeAudit.HallFixed

/-- Direct integer recurrence avoids expanding the Pascal tree in the kernel. -/
def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => bin n k * (n-k)/(k+1)

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => rw [bin,Nat.choose_zero_right]
  | succ k ih => rw [bin,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def d (x g : ℕ) := bin x (g-1)
def b (leaf : Bool) (x g : ℕ) := if leaf then total (bin x) g else d x g
def sizeN (leaf : Bool) (x g : ℕ) := b leaf x g * bin (x-1) (g-1)
def sizeD (x g : ℕ) := 2*d x g
def after (leaf : Bool) (x g e : ℕ) := sizeN leaf x g - e*sizeD x g
def base (leaf : Bool) (x g : ℕ) := sizeN leaf x g * sizeD x g
def raw (leaf : Bool) (x g e : ℕ) := g^2*b leaf x g*after leaf x g e
def penalty (leaf : Bool) (x g e : ℕ) := raw leaf x g e - g*base leaf x g

def test (leaf : Bool) (x g t : ℕ) : Bool :=
  decide (g*b leaf x g < 2*(x-g+1)*d x g ∧ sizeN leaf x g < 2^t*sizeD x g)

def accepts (leaf : Bool) (x g e : ℕ) : Bool :=
  decide ((e+1)*sizeD x g ≤ sizeN leaf x g ∧ g*base leaf x g ≤ raw leaf x g e)

def gainAt (Q u : ℕ) (leaf : Bool) (x g e : ℕ) :=
  hallGain Q u (after leaf x g e) (sizeD x g) (penalty leaf x g e) (base leaf x g)

def each (Q u gain n t e : ℕ) (leaf : Bool) (x : ℕ) : Bool :=
  if n-t ≤ x ∧ test leaf x (n-t) t = true then
    accepts leaf x (n-t) e && decide (gain ≤ gainAt Q u leaf x (n-t) e)
  else true

def all (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => all p k && p k

def check (Q u gain n t e : ℕ) (leaf : Bool) :=
  all (each Q u gain n t e leaf) (n+1)

theorem all_spec (p : ℕ → Bool) (k : ℕ) (h : all p k = true) :
    ∀ x < k, p x = true := by
  induction k with
  | zero => intro x hx;omega
  | succ k ih =>
    rw [all,Bool.and_eq_true] at h
    intro x hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt|rfl
    · exact ih h.1 x hlt
    · exact h.2

variable {x g n t e Q u gain : ℕ} {leaf : Bool}

theorem d_eq (x g : ℕ) : d x g = denominator x g := bin_eq _ _

theorem b_eq (leaf : Bool) (x g : ℕ) : b leaf x g = numerator leaf x g := by
  simp only [b,numerator,total_eq,bin_eq,d_eq]

theorem d_pos (hx : g ≤ x) : 0 < d x g := by
  rw [d,bin_eq]
  exact Nat.choose_pos (by omega)

theorem sizeD_pos (hx : g ≤ x) : 0 < sizeD x g := Nat.mul_pos (by decide) (d_pos hx)

theorem ratio_eq (leaf : Bool) (x g : ℕ) :
    ratio leaf x g = (b leaf x g:ℝ)/d x g := by rw [b_eq,d_eq];rfl

theorem cutoff_eq (leaf : Bool) (x g : ℕ) :
    cutoff leaf x g = (sizeN leaf x g:ℝ)/sizeD x g := by
  rw [cutoff,ratio_eq,sizeN,sizeD,bin_eq]
  push_cast
  ring

theorem test_iff (hx : n-t ≤ x) (hn : x ≤ n) :
    test leaf x (n-t) t = true ↔ Eligible n t leaf x := by
  have hd : 0 < (d x (n-t):ℝ) := Nat.cast_pos.mpr (d_pos hx)
  have hs : 0 < (sizeD x (n-t):ℝ) := Nat.cast_pos.mpr (sizeD_pos hx)
  rw [test,decide_eq_true_eq,Eligible, and_iff_right hx, and_iff_right hn,ratio_eq,
    cutoff_eq, ← mul_div_assoc,div_lt_iff₀ hd,div_lt_iff₀ hs]
  norm_cast

theorem after_eq (hx : g ≤ x) (h : accepts leaf x g e = true) :
    (after leaf x g e:ℝ)/sizeD x g = cutoff leaf x g - e := by
  rw [accepts,decide_eq_true_eq] at h
  have ht : e*sizeD x g ≤ sizeN leaf x g :=
    (Nat.mul_le_mul_right _ (Nat.le_succ e)).trans h.1
  have hp : 0 < (sizeD x g:ℝ) := Nat.cast_pos.mpr (sizeD_pos hx)
  rw [after,Nat.cast_sub ht,Nat.cast_mul,cutoff_eq,sub_div,mul_div_cancel_right₀ _ hp.ne']

theorem after_pos (h : accepts leaf x g e = true) : sizeD x g ≤ after leaf x g e := by
  rw [accepts,decide_eq_true_eq,add_mul,one_mul] at h
  unfold after
  omega

theorem sizeN_pos (hx : g ≤ x) (h : accepts leaf x g e = true) :
    0 < sizeN leaf x g :=
  ((sizeD_pos hx).trans_le (after_pos h)).trans_le (Nat.sub_le _ _)

theorem base_pos (hx : g ≤ x) (h : accepts leaf x g e = true) :
    0 < base leaf x g := Nat.mul_pos (sizeN_pos hx h) (sizeD_pos hx)

theorem penalty_eq (hx : g ≤ x) (h : accepts leaf x g e = true) :
    (penalty leaf x g e:ℝ) / base leaf x g =
      (g:ℝ)^2*ratio leaf x g/2*(1-(e:ℝ)/cutoff leaf x g) - g := by
  have hp : 0 < (base leaf x g:ℝ) := Nat.cast_pos.mpr (base_pos hx h)
  have hs : 0 < (sizeN leaf x g:ℝ) := Nat.cast_pos.mpr (sizeN_pos hx h)
  have hd : 0 < (d x g:ℝ) := Nat.cast_pos.mpr (d_pos hx)
  rw [accepts,decide_eq_true_eq] at h
  have ht : e*sizeD x g ≤ sizeN leaf x g :=
    (Nat.mul_le_mul_right _ (Nat.le_succ e)).trans h.1
  rw [penalty,Nat.cast_sub h.2,Nat.cast_mul,sub_div,mul_div_cancel_right₀ _ hp.ne',
    raw,after,Nat.cast_mul,Nat.cast_sub ht,base,ratio_eq,cutoff_eq,sizeD]
  push_cast
  field_simp
  ring

/-- The per-candidate numerical hypotheses in FeeFixed.makeFees follow
    from this one boolean check on the Hall parameters. -/
theorem parameters (chk : check Q u gain n t e leaf = true) (hx : Eligible n t leaf x) :
    0 < sizeD x (n-t) ∧ sizeD x (n-t) ≤ after leaf x (n-t) e ∧
    0 < base leaf x (n-t) ∧
    (after leaf x (n-t) e:ℝ)/sizeD x (n-t) ≤ cutoff leaf x (n-t) - e ∧
    (penalty leaf x (n-t) e:ℝ)/base leaf x (n-t) ≤
      ((n-t:ℕ):ℝ)^2*ratio leaf x (n-t)/2*(1-(e:ℝ)/cutoff leaf x (n-t)) - (n-t:ℕ) ∧
    gain ≤ gainAt Q u leaf x (n-t) e := by
  have H := all_spec _ _ chk x (Nat.lt_succ_of_le hx.2.1)
  rw [each,if_pos ⟨hx.1,(test_iff hx.1 hx.2.1).mpr hx⟩,Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨sizeD_pos hx.1,after_pos H.1,base_pos hx.1 H.1,
    (after_eq hx.1 H.1).le,(penalty_eq hx.1 H.1).le,H.2⟩

theorem sound (hQ : 0<Q) (chk : check Q u gain n t e leaf = true)
    {U : ℝ} (hu : val Q u ≤ U) (hx : Eligible n t leaf x) :
    (e:ℝ)+1 ≤ cutoff leaf x (n-t) ∧
    Real.exp (val Q gain) ≤ value (n-t) e U leaf x := by
  obtain ⟨hb,hab,ht,hl,hs,hg⟩ := parameters chk hx
  exact candidate_value hQ hb hab ht hu hl hs hg

end TreeAudit.HallFixed
