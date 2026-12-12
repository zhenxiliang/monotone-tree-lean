import TreeAudit.ExactRoute

/-! A5-A9 including the existence of a matching after repair. The sole
nonlocal input to the exact criterion below is a strict initial sum. -/
namespace TreeAudit.Route.Fees
open Finset Assemble Incidence Chain Reduction Potential Candidate
noncomputable section
open scoped Classical

variable {n t : ℕ} {p : Plan n} {H : Cube n → ℝ} {F G : Family n}
variable (f : Fees p)
variable (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)

include kern in
theorem hall_cover (G : Family n) (lo : p.start ≤ t) (hi : t ≤ p.stop)
    (rep : p.repair t=true) :
    Covers n t (p.lost t) G (current (targets p) Tag.due (f.Q H) t G) (decide (t=p.stop)) := by
  have len : 0 ∈ lengths p t := by simp [lengths,rep]
  have pos := f.positive t lo hi 0 len
  refine ⟨f.moment t 0,f.amount t lo hi 0 len,?_⟩
  intro x hx
  obtain ⟨good,bd⟩ := f.shadow t lo hi rep x hx
  refine ⟨good,?_⟩
  have subset : (level n t).image Tag.hall ⊆ today p t :=
    image_subset_iff.mpr fun _ h => hall_today lo hi rep h
  have nn : ∀ b ∈ today p t, 0 ≤ f.Q H t G b := by
    intro b h
    obtain ⟨hb,he⟩ := mem_filter.mp h
    exact f.Q_nonneg kern t lo G b (mem_filter.mpr ⟨hb,he.ge⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left bd (sum_nonneg nn))
  apply (div_le_iff₀ pos).mp
  rw [div_eq_mul_inv,sum_mul]
  calc
    _ = ∑ C ∈ level n t, f.Q H t G (Tag.hall C) :=
        sum_congr rfl fun C hc => by simpa only [div_eq_mul_inv] using (f.hall_value (H:=H) G C hc).symm
    _ = ∑ b ∈ (level n t).image Tag.hall, f.Q H t G b :=
        (sum_image fun _ _ _ _ h => Tag.hall.inj h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun a h _ => nn a h)

include kern in
theorem local_data (lo : p.start ≤ t) (hi : t < p.stop)
    (layer : ∀ A ∈ G, A.card=t) (F : Family n) :
    Nonempty (Local (targets p) Tag.due (f.Q H) t (p.beta t) F G) := by
  have K := kern t lo hi
  let good := retained (p.rule t) H t F G
  have vs (b : Tag n) (hb : b ∈ alive (targets p) Tag.due (t+1)) :
      0 < f.D b ∧ ∀ S, 0 ≤ f.V H (t+1) b S :=
    ⟨f.pos_D (mem_filter.mp hb).1, f.V_nonneg kern (mem_filter.mp hb).1
      (t+1) (by omega) (mem_filter.mp hb).2⟩
  refine ⟨{
    good := good
    sub := filter_subset _ _
    beta_pos := (p.counts t lo hi).1
    witnesses := fun b => b.owners (p.rule t) (n-t) H F G
    capacity := Tag.multiplicity (p.beta t)
    cover := short_cover p lo hi K layer F
    slots := fun b _ => Tag.owners_size _ _ _ _ _ _ b
    mult := fun b hb => Tag.pos_mult (mem_filter.mp hb).1 _
    payment := ?_
    x := fun a S => alloc (p.rule t) H t G (rowLabel a) S
    feasible := K.feasible layer F
    support := fun _ _ hp => alloc_support hp
    cap := fun a S => raw (p.rule t) H (n-t) (rowLabel a) S
    bound := K.alloc_le layer
    V := fun b a => f.V H t b (rowLabel a)
    Z := f.V H (t+1)
    D := f.D
    denom := fun b hb => (vs b hb).1
    pos := fun b hb => (vs b hb).2
    left := ?_
    right := fun _ _ _ _ => le_rfl
    row := ?_ }⟩
  · intro b hb hn
    rw [f.atEnd (mem_filter.mp hb).2 layer]
    exact f.payment lo hi K layer hb hn
  · intro b hb
    have h := mem_filter.mp hb
    have pos (A : Cube n) (_ : A ∈ G) : 1 ≤ 1 + f.V H t b A :=
      le_add_of_nonneg_right (f.V_nonneg kern h.1 t lo (by omega) A)
    have sub : (univ : Finset ↥good).image rowLabel ⊆ G :=
      image_subset_iff.mpr (fun a _ => (retained_info a).1)
    have bd := product_subset sub pos
    rw [prod_image rowLabel_inj.injOn] at bd
    exact div_le_div_of_nonneg_right bd (vs b hb).1.le
  · intro b hb a
    exact (f.row_full (mem_filter.mp hb).2 (layer _ (retained_info a).1)).le

/- No local combinatorial obligations or fractional assignment data are
required here. All target functions in the input sum are computed recursively. -/
include kern in
theorem embed_of_total (B : Family n) (base : Realized n p.start B)
    (initial : total (targets p) Tag.due (f.Q H) p.start B < 1) :
    Embeds (p.stop+1) n := by
  apply Reduction.criterion (targets p) Tag.due (f.Q H) p.ord p.space p.lost p.beta
    ⟨B,base,initial⟩ (fun i lo _ => f.Q_nonneg kern i lo)
    (fun i lo hi => (p.counts i lo hi).2)
  · intro i lo hi F G real sub _ _
    have layer := (realized_info real).1
    refine ⟨?_,f.local_data kern lo hi (fun A ha => layer A (sub ha)) F⟩
    cases hrep : p.repair i with
    | false => exact Or.inl (p.plain _ lo hi hrep)
    | true =>
      have cover := f.hall_cover kern G lo hi.le hrep
      rw [decide_eq_false hi.ne] at cover
      exact Or.inr cover
  · intro G _
    simpa using f.hall_cover kern G p.ord le_rfl p.terminal

end
end TreeAudit.Route.Fees
