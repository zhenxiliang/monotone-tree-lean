import TreeAudit.Tree
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The value of the constant in the approximate claim. The bounds on
the root are certified by integer inequalities, with no floating-point input. -/
namespace MO168099
noncomputable section
open Real

def entropy (a : ℝ) := a * log a - (a-1) * log (a-1)
def Rate (a : ℝ) := 1 < a ∧ a < 2 ∧ entropy a = log 2

theorem scale_entropy {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (q:ℝ) * (entropy (((p:ℝ)+q)/q) - log 2) =
      log (↑((p+q)^(p+q) : ℕ):ℝ) - log (↑(p^p * (2*q)^q : ℕ):ℝ) := by
  have h : ((p:ℝ)+q)/q - 1 = (p:ℝ)/q := by field_simp
  unfold entropy
  rw [h]
  push_cast
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
  field_simp
  ring

theorem entropy_lower {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (cmp : (p+q)^(p+q) < p^p * (2*q)^q) :
    entropy (((p:ℝ)+q)/q) < log 2 := by
  have s : (q:ℝ) * (entropy (((p:ℝ)+q)/q) - log 2) < 0 := by
    rw [scale_entropy hp hq]
    exact sub_neg.mpr (log_lt_log (by positivity) (Nat.cast_lt.mpr cmp))
  exact sub_neg.mp (neg_of_mul_neg_right s (by positivity))

theorem entropy_upper {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (cmp : p^p * (2*q)^q < (p+q)^(p+q)) :
    log 2 < entropy (((p:ℝ)+q)/q) := by
  have s : 0 < (q:ℝ) * (entropy (((p:ℝ)+q)/q) - log 2) := by
    rw [scale_entropy hp hq]
    exact sub_pos.mpr (log_lt_log (by positivity) (Nat.cast_lt.mpr cmp))
  exact sub_pos.mp (pos_of_mul_pos_right s (by positivity))

set_option exponentiation.threshold 150000 in
theorem bracket :
    entropy (129381/100000) < log 2 ∧ log 2 < entropy (129382/100000) := by
  constructor
  · convert entropy_lower (p:=29381) (q:=100000) (by decide) (by decide)
      (by decide +kernel) using 2; norm_num
  · convert entropy_upper (p:=29382) (q:=100000) (by decide) (by decide)
      (by decide +kernel) using 2; norm_num

theorem rate_exists : ∃ a : ℝ, Rate a ∧ 129381/100000 < a ∧ a < 129382/100000 := by
  let x : ℝ := 129381/100000
  let y : ℝ := 129382/100000
  have h1 : 1 < x := by norm_num [x]
  have h2 : y < 2 := by norm_num [y]
  have hxy : x ≤ y := by norm_num [x,y]
  have cp : ContinuousOn entropy (Set.Icc x y) := by
    have a : ContinuousOn (fun t : ℝ => t) (Set.Icc x y) := continuousOn_id
    have b : ContinuousOn (fun t : ℝ => t-1) (Set.Icc x y) := a.sub continuousOn_const
    exact (a.mul (a.log (fun t ht => ne_of_gt (show 0<t by linarith [ht.1])))).sub
      (b.mul (b.log (fun t ht => ne_of_gt (sub_pos.mpr (h1.trans_le ht.1)))))
  have lo : entropy x < log 2 := bracket.1
  have hi : log 2 < entropy y := bracket.2
  obtain ⟨a,⟨ax,ay⟩,e⟩ := intermediate_value_Icc hxy cp (show log 2 ∈
    Set.Icc (entropy x) (entropy y) from ⟨lo.le,hi.le⟩)
  refine ⟨a,⟨h1.trans_le ax,ay.trans_lt h2,e⟩,ax.lt_of_ne ?_,ay.lt_of_ne ?_⟩
  · intro ha
    exact lo.ne ((congrArg entropy ha).trans e)
  · intro ha
    exact hi.ne (e.symm.trans (congrArg entropy ha))

theorem log_comparison {a : ℝ} (ha : Rate a) {x : ℝ} (hx : 0 < x) :
    log 2 + log x ≤ a*log (1+x) := by
  have am := sub_pos.mpr ha.1
  have ap : 0<a := by linarith [ha.1]
  have h := log_le_sub_one_of_pos (show 0 < a*x/(1+x) by positivity)
  have k := log_le_sub_one_of_pos (show 0 < a/((a-1)*(1+x)) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h k
  have add : (a*x/(1+x) - 1)+(a-1)*(a/((a-1)*(1+x))-1)=0 := by field_simp;ring
  have eq := ha.2.2
  unfold entropy at eq
  linarith only [h,mul_le_mul_of_nonneg_left k am.le,add,eq]

theorem optimal_x {a : ℝ} (ha : Rate a) :
    1 < 1/(a-1) ∧ log 2 + log (1/(a-1)) = a*log (1+1/(a-1)) := by
  have am := sub_pos.mpr ha.1
  have ap : 0<a := by linarith [ha.1]
  refine ⟨(one_lt_div am).mpr (by linarith [ha.2.1]),?_⟩
  rw [show 1+1/(a-1)=a/(a-1) by field_simp,
    log_div (by norm_num) am.ne',log_one,log_div ap.ne' am.ne']
  have eq := ha.2.2
  unfold entropy at eq
  linarith only [eq]
end
end MO168099
