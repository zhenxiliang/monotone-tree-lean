import TreeAudit.TauMesh
import TreeAudit.MomentScalar

/-! Variable endpoint amplitudes for the optional depth-60 argument. -/
namespace TreeAudit.Moment
open Finset Route Assemble Incidence Chain Reduction Potential Candidate Branch
open PrefixBridge (Reachable)
noncomputable section
open scoped Classical
variable {n t : ℕ} {p : Plan n} {H : Cube n → ℝ} {F G : Family n}

variable (f : Fees p)
def theta (b : Tag n) :=
  let c := limitWeight (p.rule b.due) (n-b.due) b.length
  Real.log (1+f.U b*c) / c

def amplitude (H : Cube n → ℝ) (b : Tag n) (A : Cube n) :=
  if b.grouped then rise (theta f b) (b.signal H A) else f.U b

def expiring (H : Cube n → ℝ) (G : Family n) (b : Tag n) :=
  (∏ A ∈ G, (1 + amplitude f H b A * b.signal H A)) / f.D b

theorem theta_nonneg {b : Tag n} (hb : b ∈ targets p) : 0 ≤ theta f b := by
  have room : 0 < limitWeight (p.rule b.due) (n-b.due) b.length := by
    rw [limitWeight]
    split
    · apply Rule.ceiling_pos
      have ht := (valid_tag hb).2.1
      have hn := p.space
      omega
    · exact one_pos
  exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (f.pos_U hb).le room.le))) room.le

theorem amp_nonneg {b : Tag n} (hb : b ∈ targets p) (A : Cube n)
    (hp : 0 ≤ b.signal H A) : 0 ≤ amplitude f H b A := by
  unfold amplitude
  split
  · exact div_nonneg (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (mul_nonneg (theta_nonneg f hb) hp))) hp
  · exact (f.pos_U hb).le

theorem amp_eq {b : Tag n} (hb : b.grouped) (A : Cube n) :
    1 + amplitude f H b A * b.signal H A = Real.exp (theta f b * b.signal H A) := by
  rw [amplitude,if_pos hb,rise]
  by_cases hx : b.signal H A = 0
  · simp [hx]
  · rw [div_mul_cancel₀ _ hx];ring

theorem payment (lo : p.start ≤ t) (hi : t < p.stop) (K : Kernel (p.rule t) H t)
    (layer : ∀ A ∈ G, A.card=t) {b : Tag n} (hb : b ∈ today p t)
    (cover : (b.owners (p.rule t) (n-t) H F G).Nonempty) :
    ((b.multiplicity (p.beta t)):ℝ)/(p.beta t) ≤ expiring f H G b := by
  obtain ⟨h',eq⟩ := mem_filter.mp hb
  unfold Tag.owners at cover
  split at cover
  case isFalse => simp at cover
  rename_i hits
  obtain ⟨a,ha⟩ := cover
  have own := (mem_filter.mp ha).2
  have markedRow : ∃ A : Cube n, A.card=t := by
    obtain ⟨S,_,q⟩ := exists_subsuperset_card_eq (empty_subset (univ : Cube n))
      (show (∅ : Cube n).card ≤ t by simp)
      (by rw [card_univ,Fintype.card_fin];exact K.lt.le)
    exact ⟨S,q.2⟩
  obtain ⟨A,hA⟩ := markedRow
  have hl : 0 < b.length := by
    have hv := (valid_tag h').2.2
    cases b with
    | hall _ => exact False.elim own
    | single _ => exact Nat.zero_lt_one
    | group _ _ => exact lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
  obtain ⟨mult,bar,hc,_⟩ := Tag.local_info hb K hA hl
  have hlen := Tag.length_mem h'
  rw [eq] at hlen
  have div := f.witness _ lo hi _ hlen hl
  have priceBound : f.D b ≤ (p.beta t : ℝ) / (b.multiplicity (p.beta t):ℝ) *
      (1+f.U b*limitWeight (p.rule t) (n-t) b.length) ^
        (quota (p.rule t) (n-t) b.length / limitWeight (p.rule t) (n-t) b.length) := by
    simpa only [Fees.D,Fees.U,eq,mult,price] using div
  have enough : quota (p.rule t) (n-t) b.length ≤ ∑ A ∈ G, b.signal H A := bar ▸ hits
  have pos := f.pos_U h'
  have all := fun a ha => (Tag.local_info hb K (layer a ha) hl).2.2.2
  have multpos : (0:ℝ) < b.multiplicity (p.beta t) :=
    Nat.cast_pos.mpr (Tag.pos_mult h' (p.beta t))
  have betapos : (0:ℝ) < p.beta t := Nat.cast_pos.mpr (p.counts t lo hi).1
  by_cases grouped : b.grouped
  · have ep := theta_nonneg f h'
    have expbound :
        (1 + f.U b * limitWeight (p.rule t) (n-t) b.length) ^
          (quota (p.rule t) (n-t) b.length / limitWeight (p.rule t) (n-t) b.length) ≤
        ∏ A ∈ G, (1 + amplitude f H b A * b.signal H A) := by
      have posbase : 0 < 1 + f.U b * limitWeight (p.rule t) (n-t) b.length :=
        add_pos one_pos (mul_pos pos hc)
      rw [Real.rpow_def_of_pos posbase]
      simp_rw [amp_eq f grouped]
      rw [← Real.exp_sum, ← mul_sum]
      apply Real.exp_le_exp.mpr
      apply le_trans _ (mul_le_mul_of_nonneg_left enough ep)
      unfold theta
      rw [eq]
      exact le_of_eq (by ring)
    unfold expiring
    apply (le_div_iff₀ (f.pos_D h')).mpr
    apply le_trans _ expbound
    apply (mul_le_mul_of_nonneg_left priceBound (div_nonneg multpos.le betapos.le)).trans
    rw [← mul_assoc,div_mul_div_cancel₀ betapos.ne',div_self multpos.ne',one_mul]
  · simp only [expiring,amplitude,if_neg grouped]
    refine (witnessCharge G (b.signal H) pos.le hc multpos betapos all enough).trans ?_
    apply div_le_div_of_nonneg_left _ (f.pos_D h') priceBound
    exact prod_nonneg fun x hx => add_nonneg zero_le_one (mul_nonneg pos.le (all x hx).1)

def off (H : Cube n → ℝ) (b : Tag n) (A : Cube n) : ℝ :=
  match b with
  | .hall C => f.U (.hall C) * (Tag.hall C).signal H A
  | _ => 0

/-- The row recurrence runs backwards. If a wrong-size label is queried, its
contribution is set to zero except in the final count to avoid any support conditions on global states. -/
def backward (H : Cube n → ℝ) (b : Tag n) : ℕ → Cube n → ℝ
  | 0, A => if A.card=b.due then amplitude f H b A*b.signal H A else off f H b A
  | v+1,A =>
    let i := b.due-(v+1)
    if A.card=i then
      (∏ S ∈ upper A, (1 + raw (p.rule i) H (n-i) A S * backward H b v S)) - 1
    else 0

def V (H : Cube n → ℝ) (i : ℕ) (b : Tag n) : Cube n → ℝ :=
  backward f H b (b.due-i)

def Q (H : Cube n → ℝ) : Signal n (Tag n) :=
  fun i G b => (∏ A ∈ G, (1+V f H i b A)) / f.D b

theorem atEnd {i : ℕ} {b : Tag n} (he : b.due=i)
    (layer : ∀ A ∈ G, A.card=i) : Q f H i G b = expiring f H G b := by
  unfold Q expiring
  congr 1
  apply prod_congr rfl
  intro A ha
  rw [V,he,Nat.sub_self,backward,layer _ ha,he,if_pos rfl]

theorem step {i : ℕ} {b : Tag n} (h : i < b.due) {A : Cube n} (ha : A.card=i) :
    1 + V f H i b A = ∏ S ∈ upper A, (1 + raw (p.rule i) H (n-i) A S * V f H (i+1) b S) := by
  have e : b.due-i=b.due-(i+1)+1 := by omega
  unfold V
  rw [e,backward,show b.due-(b.due-(i+1)+1)=i by omega,if_pos ha]
  ring

theorem row_full {i : ℕ} {b : Tag n} (h : i < b.due) {A : Cube n} (ha : A.card=i) :
    ∏ S, (1 + raw (p.rule i) H (n-i) A S * V f H (i+1) b S) = 1 + V f H i b A := by
  rw [step f h ha]
  symm
  apply prod_subset (subset_univ _)
  intro S _ hn
  simp [raw,prob,Route.weight,hn]

theorem V_nonneg
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    {b : Tag n} (hb : b ∈ targets p)
    (i : ℕ) (hi : p.start ≤ i) (hit : i ≤ b.due) (A : Cube n) :
    0 ≤ V f H i b A := by
  induction hit using Nat.decreasingInduction generalizing A with
  | self =>
    rw [V,Nat.sub_self,backward]
    split
    · rename_i e
      exact mul_nonneg (amp_nonneg f hb A (Tag.nonneg hb kern e)) (Tag.nonneg hb kern e)
    · cases b with
      | hall C =>
        rw [off]
        apply mul_nonneg (f.pos_U hb).le
        simp [Tag.signal]; split <;> norm_num
      | single _ | group _ _ => exact le_rfl
  | of_succ i lt ih =>
    by_cases ha : A.card=i
    · apply nonneg_of_le_add_right (a:=1)
      rw [step f lt ha]
      apply one_product
      intro S _
      have k := kern i hi (lt.trans_le (valid_tag hb).2.1)
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (p.rule i).amp_pos.le)
        (k.prob_bounds ha S).1) (ih (by omega) S))
    · have e : b.due-i=b.due-(i+1)+1 := by omega
      rw [V,e,backward,show b.due-(b.due-(i+1)+1)=i by omega,if_neg ha]

theorem Q_nonneg
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    (i : ℕ) (hi : p.start ≤ i) (G : Family n) (b : Tag n)
    (hb : b ∈ alive (targets p) Tag.due i) : 0 ≤ Q f H i G b := by
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  apply div_nonneg _ (f.pos_D hb).le
  exact prod_nonneg fun A _ => add_nonneg zero_le_one (V_nonneg f kern hb i hi he A)

theorem hall_value (G : Family n)
    (C : Cube n) (hc : C ∈ level n t) :
    Q f H t G (Tag.hall C) = (1+f.moment t 0)^(near G C).card / f.divisor t 0 := by
  have eq : (Tag.hall C).due=t := mem_level.mp hc
  have atHall (A : Cube n) : V f H t (Tag.hall C) A =
      f.moment t 0 * (Tag.hall C).signal H A := by
    simp [V,eq,backward,off,amplitude,Tag.grouped,Fees.U,Tag.length]
  unfold Q Fees.D
  simp only [eq,Tag.length,atHall]
  congr 1
  rw [← prod_const]
  unfold near
  rw [prod_filter]
  refine prod_congr rfl ?_
  intro A _
  rw [Tag.signal]
  split <;> simp

variable (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)

include kern in
theorem hall_cover (G : Family n) (lo : p.start ≤ t) (hi : t ≤ p.stop)
    (rep : p.repair t=true) :
    Covers n t (p.lost t) G (current (targets p) Tag.due (Q f H) t G) (decide (t=p.stop)) := by
  have len : 0 ∈ lengths p t := by simp [lengths,rep]
  have pos := f.positive t lo hi 0 len
  refine ⟨f.moment t 0,f.amount t lo hi 0 len,?_⟩
  intro x hx
  obtain ⟨good,bd⟩ := f.shadow t lo hi rep x hx
  refine ⟨good,?_⟩
  have subset : (level n t).image Tag.hall ⊆ today p t :=
    image_subset_iff.mpr fun _ h => hall_today lo hi rep h
  have nn : ∀ b ∈ today p t, 0 ≤ Q f H t G b := by
    intro b h
    obtain ⟨hb,he⟩ := mem_filter.mp h
    exact Q_nonneg f kern t lo G b (mem_filter.mpr ⟨hb,he.ge⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left bd (sum_nonneg nn))
  apply (div_le_iff₀ pos).mp
  rw [div_eq_mul_inv,sum_mul]
  calc
    _ = ∑ C ∈ level n t, Q f H t G (Tag.hall C) :=
        sum_congr rfl fun C hc => by simpa only [div_eq_mul_inv] using (hall_value f (H:=H) G C hc).symm
    _ = ∑ b ∈ (level n t).image Tag.hall, Q f H t G b :=
        (sum_image fun _ _ _ _ h => Tag.hall.inj h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun a h _ => nn a h)

include kern in
theorem local_data (lo : p.start ≤ t) (hi : t < p.stop)
    (layer : ∀ A ∈ G, A.card=t) (F : Family n) :
    Nonempty (Local (targets p) Tag.due (Q f H) t (p.beta t) F G) := by
  have K := kern t lo hi
  let good := retained (p.rule t) H t F G
  have vs (b : Tag n) (hb : b ∈ alive (targets p) Tag.due (t+1)) :
      0 < f.D b ∧ ∀ S, 0 ≤ V f H (t+1) b S :=
    ⟨f.pos_D (mem_filter.mp hb).1, V_nonneg f kern (mem_filter.mp hb).1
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
    V := fun b a => V f H t b (rowLabel a)
    Z := V f H (t+1)
    D := f.D
    denom := fun b hb => (vs b hb).1
    pos := fun b hb => (vs b hb).2
    left := ?_
    right := fun _ _ _ _ => le_rfl
    row := ?_ }⟩
  · intro b hb hn
    rw [atEnd f (mem_filter.mp hb).2 layer]
    exact payment f lo hi K layer hb hn
  · intro b hb
    have h := mem_filter.mp hb
    have pos (A : Cube n) (_ : A ∈ G) : 1 ≤ 1 + V f H t b A :=
      le_add_of_nonneg_right (V_nonneg f kern h.1 t lo (by omega) A)
    have sub : (univ : Finset ↥good).image rowLabel ⊆ G :=
      image_subset_iff.mpr (fun a _ => (retained_info a).1)
    have bd := product_subset sub pos
    rw [prod_image rowLabel_inj.injOn] at bd
    exact div_le_div_of_nonneg_right bd (vs b hb).1.le
  · intro b hb a
    exact (row_full f (mem_filter.mp hb).2 (layer _ (retained_info a).1)).le

/- No local combinatorial obligations or fractional assignment data are
required here. All target functions in the input sum are computed recursively. -/
include kern in
theorem embed_of_total (B : Family n) (base : Realized n p.start B)
    (initial : total (targets p) Tag.due (Q f H) p.start B < 1) :
    Embeds (p.stop+1) n := by
  apply Reduction.criterion (targets p) Tag.due (Q f H) p.ord p.space p.lost p.beta
    ⟨B,base,initial⟩ (fun i lo _ => Q_nonneg f kern i lo)
    (fun i lo hi => (p.counts i lo hi).2)
  · intro i lo hi F G real sub _ _
    have layer := (realized_info real).1
    refine ⟨?_,local_data f kern lo hi (fun A ha => layer A (sub ha)) F⟩
    cases hrep : p.repair i with
    | false => exact Or.inl (p.plain _ lo hi hrep)
    | true =>
      have cover := hall_cover f kern G lo hi.le hrep
      rw [decide_eq_false hi.ne] at cover
      exact Or.inr cover
  · intro G _
    simpa using hall_cover f kern G p.ord le_rfl p.terminal

def first (H : Cube n → ℝ) (b : Tag n) (A : Cube n) :=
  ∑ S ∈ upper A, raw (p.rule p.start) H (n-p.start) A S * V f H (p.start+1) b S

include kern in
theorem exp_first {b : Tag n} (hb : b ∈ targets p) (ht : p.start < b.due)
    {B : Family n} (base : Realized n p.start B) :
    Q f H p.start B b ≤ Real.exp (∑ A ∈ B, first f H b A) / f.D b := by
  apply div_le_div_of_nonneg_right _ (f.pos_D hb).le
  rw [Real.exp_sum]
  have K := kern _ le_rfl (ht.trans_le (valid_tag hb).2.1)
  refine prod_le_prod (fun A _ => add_nonneg zero_le_one
    (V_nonneg f kern hb _ le_rfl ht.le A)) ?_
  intro A hA
  have ha := (realized_info base).1 A hA
  rw [step f ht ha,first,Real.exp_sum]
  apply prod_le_prod
  · intro S _
    have hW := (K.prob_bounds ha S).1
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (p.rule p.start).amp_pos.le) hW)
      (V_nonneg f kern hb _ (by omega) ht S))
  · exact fun S _ => by rw [add_comm];exact Real.add_one_le_exp _

end
end TreeAudit.Moment
