import TreeAudit.MomentScalar
import TreeAudit.Target

/-!
The Johnson graph on an actual fixed layer. The row/column size upper
bound is enough for Jensen because we may pad a row by zero exponents.
-/
namespace TreeAudit.Moment
open Finset Route Assemble Incidence
open scoped Classical
noncomputable section

variable {n h : ℕ} {C E : Cube n}

theorem near_symm (hc : C ∈ level n h) (he : E ∈ level n h) :
    E ∈ near (level n h) C ↔ C ∈ near (level n h) E := by
  have h1 := card_sdiff_add_card_inter E C
  have h2 := card_sdiff_add_card_inter C E
  rw [inter_comm E C,mem_level.mp he] at h1
  rw [mem_level.mp hc] at h2
  simp only [near,mem_filter,hc,he,true_and]
  omega

theorem degree (hc : C ∈ level n h) : (near (level n h) C).card ≤ (n-h)*h := by
  let pairs := Cᶜ ×ˢ C
  let out (p : Fin n × Fin n) := insert p.1 (C.erase p.2)
  have sub : near (level n h) C ⊆ pairs.image out := by
    intro E he
    obtain ⟨he',one⟩ := mem_filter.mp he
    have one' := (mem_filter.mp ((near_symm hc he').mp he)).2
    obtain ⟨y,hy⟩ := card_eq_one.mp one
    obtain ⟨x,hx⟩ := card_eq_one.mp one'
    have hy0 := mem_sdiff.mp (show y ∈ E \ C by rw [hy];simp)
    have hx0 := mem_sdiff.mp (show x ∈ C \ E by rw [hx];simp)
    refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨mem_compl.mpr hy0.2,hx0.1⟩,?_⟩
    ext z
    change z ∈ insert y (C.erase x) ↔ z ∈ E
    rw [mem_insert,mem_erase]
    constructor
    · rintro (rfl|⟨hne,hc⟩)
      · exact hy0.1
      · by_contra ne
        have mem : z ∈ C \ E := mem_sdiff.mpr ⟨hc,ne⟩
        rw [hx] at mem
        exact hne (mem_singleton.mp mem)
    · intro hz
      by_cases hzc : z ∈ C
      · exact Or.inr ⟨fun e => hx0.2 (e ▸ hz),hzc⟩
      · have mem : z ∈ E \ C := mem_sdiff.mpr ⟨hz,hzc⟩
        rw [hy] at mem
        exact Or.inl (mem_singleton.mp mem)
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [show pairs = Cᶜ ×ˢ C from rfl,card_product,card_compl,Fintype.card_fin,mem_level.mp hc]

variable {ι : Type*}

/-- Convexity at the row's actual upper exponent, with m-card(s) copies
of zero in the right-hand average. -/
theorem average_exp (s : Finset ι) (f : ι → ℝ) {m R : ℝ}
    (hc : (s.card:ℝ) ≤ m) (hr : m*R ≤ ∑ x ∈ s, f x) :
    m * (Real.exp R - 1) ≤ ∑ x ∈ s, (Real.exp (f x) - 1) := by
  have tangent (z : ℝ) : Real.exp R * (1+(z-R)) ≤ Real.exp z := by
    apply (mul_le_mul_of_nonneg_left (show 1+(z-R) ≤ Real.exp (z-R) by
      rw [add_comm];exact Real.add_one_le_exp _) (Real.exp_pos R).le).trans
    rw [←Real.exp_add,add_sub_cancel]
  have bound := sum_le_sum (s:=s) fun x _ => tangent (f x)
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib] at bound
  simp only [sum_const,nsmul_eq_mul,mul_one] at bound
  have pad := mul_le_mul_of_nonneg_left (tangent 0) (sub_nonneg.mpr hc)
  rw [Real.exp_zero] at pad
  have h := mul_le_mul_of_nonneg_left hr (Real.exp_pos R).le
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [pad,h,bound]

/-- Re-index an ordered sum over adjacent labels with the same two layers. -/
theorem transpose (f : Cube n → ℝ) :
    (∑ C ∈ level n h, ∑ E ∈ near (level n h) C, f E) =
      ∑ E ∈ level n h, ((near (level n h) E).card:ℝ)*f E := by
  have slice (A : Cube n) : near (level n h) A =
      (level n h).filter (fun B => B ∈ near (level n h) A) := by
    ext X
    simp [near,and_assoc]
  calc
    _ = ∑ C ∈ level n h, ∑ E ∈ level n h, if E ∈ near (level n h) C then f E else 0 := by
      apply sum_congr rfl
      intro C _
      rw [←sum_filter,←slice]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro E he
      simp_rw [←nsmul_eq_mul,←sum_const]
      rw [slice E,sum_filter]
      exact sum_congr rfl fun C hc => by simp only [near_symm hc he]

/-- Equation (4) of the depth-60 note, first with 1 subtracted. -/
theorem johnson (S R : Cube n → ℝ) (hh : 0 < h) (hn : h<n)
    (hs : ∀ E ∈ level n h, 0 ≤ S E)
    (cost : ∀ C ∈ level n h, ((n-h:ℕ):ℝ) * h * R C ≤
      ∑ E ∈ near (level n h) C, S E) :
    (∑ C ∈ level n h, Real.exp (R C)) ≤ ∑ E ∈ level n h, Real.exp (S E) := by
  let m := ((n-h:ℕ):ℝ) * h
  have pos : 0 < m := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)) (Nat.cast_pos.mpr hh)
  have d (C) (hc : C ∈ level n h) : ((near (level n h) C).card:ℝ) ≤ m := by
    unfold m
    exact_mod_cast degree hc
  have s := sum_le_sum (s:=level n h) fun C hc => average_exp _ S (d C hc) (cost C hc)
  rw [transpose (fun E => Real.exp (S E) - 1),←mul_sum] at s
  have q := s.trans (sum_le_sum (s:=level n h) fun E he =>
    mul_le_mul_of_nonneg_right (d E he)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hs E he))))
  rw [←mul_sum] at q
  have z := le_of_mul_le_mul_left q pos
  rw [sum_sub_distrib,sum_sub_distrib] at z
  exact (sub_le_sub_iff_right _).mp z

/-- Final tilt accounting, valid with any second-moment upper bound D. -/
theorem terminal_budget (S R W Y : Cube n → ℝ) (hh : 0 < h) (hn : h<n)
    (hs : ∀ E ∈ level n h, 0 ≤ S E)
    (cost : ∀ C ∈ level n h, ((n-h:ℕ):ℝ) * h * R C ≤
      ∑ E ∈ near (level n h) C, S E)
    {D J μ : ℝ} (hD : 0 < D) (hJ : 0 ≤ J)
    (hμ : ∑ i ∈ level n h, W i ≤ ((level n h).card:ℝ) * μ)
    (hmix : ∑ i ∈ level n h, W i * Y i ≤ (∑ i ∈ level n h, W i) * D)
    (hedge : ∀ i ∈ level n h, Real.exp (S i) - 1 ≤ W i * tilt D (Y i) * J) :
    (∑ C ∈ level n h, Real.exp (R C)) ≤ ((level n h).card:ℝ) * (1+μ*J) := by
  refine (johnson S R hh hn hs cost).trans ?_
  have t := sum_le_sum hedge
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_mul] at t
  have w := mul_le_mul_of_nonneg_right ((tilt_sum _ W Y hD hmix).trans hμ) hJ
  linarith only [t,w]

end
end TreeAudit.Moment
