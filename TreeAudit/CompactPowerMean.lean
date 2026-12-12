import TreeAudit.CompactPathSum
import TreeAudit.PrefixRandom

/-! C2 with the same recent-bit code as A. A forced mismatch in a recent
position can only reduce the Bernoulli moment. -/
namespace TreeAudit.CompactPowerMean
open TreeAudit.CompactBands TreeAudit.Prefix TreeAudit.Mixture TreeAudit.CompactEndpoint Finset
open scoped Classical
noncomputable section

def widths (j b : ℕ) (i : Fin j) := min (i.val+1) b

def bern {j : ℕ} {q : Fin j → ℕ} (p : ℝ) (a : Table q) : ℝ :=
  ∑ u : Bits j, p ^ (misses (maps a) univ u)

variable {n d j b B : ℕ} {q : Fin j → ℕ} {s i : Fin j} {p : ℝ}

theorem bern_sum (q : Fin j → ℕ) (p : ℝ) {u : Bits j}
    (h : First u s) (S : Finset (Fin j)) :
    ∑ a : Table q, p^(misses (maps a) S u) =
      (Fintype.card (Table q):ℝ) * ∏ i ∈ S, (p+(1-p)*matchProb q s i) := by
  induction S using Finset.induction_on with
  | empty => simp [misses]
  | @insert i S hi ih =>
    rw [Prefix.sum_insert q h hi (fun r => p^r),prod_insert hi]
    simp only [pow_succ,← sum_mul,ih]
    ring

theorem match_small (h : s.val < i.val) :
    matchProb (widths j b) s i ≤ 1/(2:ℝ)^b := by
  unfold matchProb widths
  rw [if_neg (not_lt.mpr h.le)]
  split
  · rename_i hb
    rw [min_eq_right (show b ≤ i.val+1 by omega)]
  · positivity

theorem beta_bound (hp : P ≤ p) (hp' : p ≤ 1) (h : s.val < i.val) :
    p+(1-p)*matchProb (widths j b) s i ≤ p*beta (2^b) := by
  have hh := mul_le_mul_of_nonneg_left (match_small (b:=b) h) (sub_nonneg.mpr hp')
  refine (add_le_add (le_refl p) hh).trans ?_
  unfold beta
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hc : 1533*(1-p) ≤ 467*p := by unfold P at hp;linarith
  rw [mul_add p, mul_one]
  apply add_le_add le_rfl
  rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0≤(2:ℝ)^b)]

theorem bern_bound (hb : 1 ≤ b) (hp : P ≤ p) (hp' : p ≤ 1)
    (s : Fin j) :
    ∏ i : Fin j, (p+(1-p)*matchProb (widths j b) s i) ≤
      p*(p*beta (2^b))^(j-(s.val+1)) := by
  have p0 : 0 < p := by unfold P at hp;linarith
  have nonneg (i : Fin j) (_ : i ∈ (univ : Finset (Fin j))) :
      0 ≤ p+(1-p)*matchProb (widths j b) s i := by
    apply add_nonneg p0.le (mul_nonneg (sub_nonneg.mpr hp') _)
    unfold matchProb
    split_ifs <;> positivity
  calc
    _ ≤ ∏ i : Fin j, ((if i=s then p else 1) *
        (if i ∈ tailSet s then p*beta (2^b) else 1)) := by
      apply prod_le_prod nonneg
      intro i _
      rcases lt_trichotomy i.val s.val with lt|eq|gt
      · have ne : i ≠ s := fun a => by subst i;omega
        rw [if_neg ne,if_neg (by rw [mem_tailSet];omega),matchProb,if_pos lt];linarith
      · have e : i=s := Fin.ext eq
        subst i
        have hpos : 0 < widths j b s := by unfold widths;omega
        rw [if_pos rfl,if_neg (by rw [mem_tailSet];omega),matchProb,
          if_neg (lt_irrefl _),if_neg (by omega)]
        linarith
      · have ne : i ≠ s := fun a => by subst i;omega
        rw [if_neg ne,if_pos (mem_tailSet.mpr gt),one_mul]
        exact beta_bound hp hp' gt
    _ = _ := by
      rw [prod_mul_distrib,prod_ite_eq' _ s (fun _ => p),if_pos (mem_univ _),
        prod_ite_mem,inter_eq_right.mpr (subset_univ _),prod_const,tailSet_card]

theorem split_price (hp : P ≤ p) (s : Fin j) (B : ℕ) :
    (2:ℝ)^(j-(s.val+1))*(p*(p*beta B)^(j-(s.val+1))) ≤
      (2*p)^j*(P*(1/(2*P))^(s.val+1)*(beta B)^(j-1-s.val)) := by
  have p0 : 0 < p := by unfold P at hp;linarith
  have P0 : 0 < P := by norm_num [P]
  have hval : p ≤ (2*p)^(s.val+1)*(P*(1/(2*P))^(s.val+1)) := by
    rw [← mul_assoc,mul_right_comm,← mul_pow,show 2*p*(1/(2*P))=p/P by field_simp;ring]
    have hm : 1 ≤ p/P := (one_le_div P0).mpr hp
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hm (show 1≤s.val+1 by omega)) P0.le)
    rw [pow_one,div_mul_cancel₀ _ P0.ne']
  have hpos : 0 ≤ (2*p*beta B)^(j-(s.val+1)) := by unfold beta;positivity
  have hmul := mul_le_mul_of_nonneg_left hval hpos
  rw [show j-1-s.val=j-(s.val+1) by omega]
  have e : (2*p)^j = (2*p)^(j-(s.val+1))*(2*p)^(s.val+1) := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.succ_le_of_lt s.isLt)]
  rw [e,mul_pow p]
  rw [mul_pow,mul_pow (2:ℝ)] at hmul
  rw [mul_pow (2:ℝ)]
  linarith only [hmul]

theorem sum_bound (j : ℕ) (hb : 1 ≤ b) (hp : P ≤ p) (hp' : p ≤ 1) :
    (∑ a : Table (widths j b), bern p a) ≤
      (Fintype.card (Table (widths j b)) : ℝ)*((2*p)^j*D j (2^b)) := by
  let q := widths j b
  let A := (Fintype.card (Table q) : ℝ)
  let price := fun k : ℕ => P*(1/(2*P))^(k+1)*(beta (2^b))^(j-1-k)
  have hmain (s : Fin j) :
      ∑ u ∈ univ.filter (fun u => First u s), ∑ a : Table q,
        p ^ (misses (maps a) univ u) ≤ A * ((2*p)^j*price s.val) := by
    have hp0 : 0 ≤ (A:ℝ) := by unfold A;positivity
    have comp (u : Bits j) (hu : u ∈ univ.filter (fun u => First u s)) :
        ∑ a : Table q, p^(misses (maps a) univ u) ≤
          A * (p*(p*beta (2^b))^(j-(s.val+1))) := by
      rw [bern_sum q p (mem_filter.mp hu).2]
      exact mul_le_mul_of_nonneg_left (bern_bound hb hp hp' s) hp0
    have h := sum_le_sum comp
    rw [sum_const,nsmul_eq_mul,count_first,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (split_price hp s (2^b)) hp0)
  have p0 : 0 < p := by unfold P at hp;linarith
  have P0 : 0 < P := by norm_num [P]
  have hz : 1 ≤ (2*p)^j * (1/(2*P))^j := by
    rw [← mul_pow]
    apply one_le_pow₀
    rw [mul_one_div]
    exact (one_le_div (by positivity)).mpr (by linarith)
  have hzero : (∑ a : Table q, p^(misses (maps a) univ (0 : Bits j))) ≤
      A*((2*p)^j*(1/(2*P))^j) := by
    have eq (a : Table q) : misses (maps a) univ 0 = 0 := by simp [misses]
    simp only [eq,pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hz
  unfold bern
  rw [sum_comm,partition_words]
  have hs := sum_le_sum (s:=univ) (fun s _ => hmain s)
  rw [← mul_sum,← mul_sum,Fin.sum_univ_eq_sum_range price] at hs
  rw [CompactBands.D,mul_add,mul_add]
  exact add_le_add hzero hs

theorem exists_bern (j : ℕ) (hb : 1 ≤ b) (hp : P ≤ p) (hp' : p ≤ 1) :
    ∃ a : Table (widths j b), bern p a ≤ (2*p)^j*D j (2^b) := by
  have h := sum_bound j hb hp hp'
  let q := widths j b
  have bound : (∑ a : Table q, bern p a) ≤
      ∑ _a : Table q, (2*p)^j*D j (2^b) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact h
  obtain ⟨a,_,h⟩ := exists_le_of_sum_le univ_nonempty bound
  exact ⟨a,h⟩

/-- The power moment is invariant under translation of the reference path. -/
theorem translate (e : Blocks q n) (a : Table q) (p : ℝ) (u : Bits j) :
    ∑ v : Bits j, p^(node e a v \ node e a u).card = bern p a := by
  rw [← Equiv.sum_comp (Equiv.addRight u)]
  refine sum_congr rfl fun v _ => ?_
  change p^(node e a (v+u) \ node e a u).card = p^(misses (maps a) univ v)
  have h0 : (node e a 0).image (shift e a u) = node e a u := by rw [shift_node,zero_add]
  have eq : node e a (v+u) \ node e a u =
      (node e a v \ node e a 0).image (shift e a u) := by
    rw [image_sdiff _ _ (shift e a u).injective,h0,shift_node]
  rw [eq,card_image_of_injective _ (shift e a u).injective]
  exact congrArg (fun k : ℕ => p^k)
    (outside_count (maps a) univ (code e) (fun i _ => code_inj e i)
      (fun i _ k _ => code_disjoint e i k) v)

end
end TreeAudit.CompactPowerMean
