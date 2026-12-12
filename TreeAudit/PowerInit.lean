import TreeAudit.PowerScore
import TreeAudit.PrefixBridge

/-! C2. Compare the actual finite prefix with its Bernoulli envelope.
The same selected table works for every initial word and every forced
set. No independence across events for different endpoints is used. -/
namespace TreeAudit.PowerInit
open TreeAudit.Prefix TreeAudit.Bands TreeAudit.PowerMean TreeAudit.PowerScore
open TreeAudit.Endpoint TreeAudit.Swap TreeAudit.Mixture Finset
open scoped Classical
noncomputable section

variable {j n d b B : ℕ} {q : Fin j → ℕ}

theorem moment_le (a : Table q) (hj : 0 < j) (hjd : j ≤ d) (hdn : d < n) :
    moment n d (smoothing n j) a ≤ bern ((d:ℝ)/n) a := by
  refine sum_le_sum fun u _ => score_bound hj hjd hdn ?_
  unfold misses
  exact (card_le_univ _).trans (Fintype.card_fin j).le

theorem spectral_le (hb : 1 ≤ b) (hj : 0 < j) (hjd : j ≤ d) (hdn : d < n)
    (hp : P ≤ (d:ℝ)/n) :
    spectral n d (smoothing n j) (widths j b) ≤ M n d j * D j (2^b) := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hi : (d:ℝ)/n ≤ 1 := (div_le_one nn).mpr (by exact_mod_cast hdn.le)
  rw [← tableMean_eq,tableMean, div_le_iff₀ (table_pos _), mul_comm]
  refine (sum_le_sum (fun a _ => moment_le a hj hjd hdn)).trans ?_
  exact sum_bound _ hb hp hi

theorem suppression {p : ℝ} (hp : P ≤ p) (hp' : p ≤ 1)
    {A X Y : Cube n} (hs : A ⊆ X) :
    p ^ (Y \ X).card ≤ p ^ (Y \ A).card * (1/P)^(X.card-A.card) := by
  have h0 : 0 < P := by norm_num [P]
  have h1 := h0.trans_le hp
  have bound : (Y \ A).card ≤ (Y \ X).card+(X.card-A.card) := by
    rw [← card_sdiff hs]
    have sub : Y \ A ⊆ (Y \ X) ∪ (X \ A) := by
      intro v hv
      obtain ⟨hy,ha⟩ := mem_sdiff.mp hv
      by_cases h : v ∈ X
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,ha⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  rw [div_pow,one_pow, mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ p^(Y \ X).card * p^(X.card-A.card) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hp _) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_of_le_one h1.le hp' bound

theorem forced {A : Cube n} (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (v : Bits j) (hsub : node e a v ⊆ A) (hj : 0 < j) (ha : A.card ≤ d) (hdn : d < n)
    (hp : P ≤ (d:ℝ)/n)
    (hb : bern ((d:ℝ)/n) a ≤ M n d j * D j B) :
    hatMean (family e a) A d (smoothing n j) (M n d j) ≤ D j B * (1/P)^(A.card-j) := by
  have hja : j ≤ A.card := (node_card e a v) ▸ card_le_card hsub
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hi : (d:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hdn.le)
  have hm : 0 < M n d j := by
    have hd : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    unfold M
    positivity
  rw [hatMean_sum e a hq,div_le_iff₀ hm]
  have point (u : Bits j) :
      TreeAudit.Mixture.weight A (node e a) d (smoothing n j) u ≤
        ((d:ℝ)/n)^(node e a u \ node e a v).card * (1/P)^(A.card-j) := by
    rw [weight_score _ _ ha hdn.le]
    have hh : (node e a u \ A).card ≤ j :=
      (card_le_card sdiff_subset).trans (node_card e a u).le
    have sup := suppression hp hi (Y:=node e a u) hsub
    rw [node_card] at sup
    exact (score_bound (hj.trans_le hja) ha hdn hh).trans sup
  refine (sum_le_sum (fun u _ => point u)).trans ?_
  rw [← sum_mul,translate e a]
  calc
    _ ≤ M n d j * D j B * (1/P)^(A.card-j) :=
      mul_le_mul_of_nonneg_right hb (by unfold P; positivity)
    _ = _ := by ring

theorem select (h : Safe n j B) (hjd : j ≤ d) (hdn : d < n) (hp : P ≤ (d:ℝ)/n) :
    ∃ (q : Fin j → ℕ) (_e : Blocks q n) (a : Table q),
      (∀ i, 0 < q i) ∧ (∑ i, 2^(q i)) = slots j B ∧
      bern ((d:ℝ)/n) a ≤ M n d j * D j B := by
  obtain ⟨b,hb,rfl,hs,hs'⟩ := h.slot_sum
  have hpos (i : Fin j) : 0 < widths j b i := by unfold widths;omega
  have slots' : ∑ i, 2^(widths j b i) = slots j (2^b) := hs
  obtain ⟨e⟩ := blocks_exist (q:=widths j b) (slots'.le.trans hs')
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hi : (d:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hdn.le)
  obtain ⟨a,ha⟩ := exists_bern j (b:=b) (by omega) hp hi
  exact ⟨widths j b,e,a,hpos,slots',ha⟩

end
end TreeAudit.PowerInit
