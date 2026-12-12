import TreeAudit.LineLongPrefix
import TreeAudit.LineLongAmp

/-! The per-target majorant and its initial mass, abstracting the common
amplification bound into a parameter. -/
namespace TreeAudit.LineLongRate
open Finset TreeAudit.LineBands TreeAudit.LinePathScale TreeAudit.Route TreeAudit.LineLongShape
open TreeAudit.Assemble TreeAudit.LineEndpoint TreeAudit.LongControl TreeAudit.LineLongAmp
open TreeAudit.LineLongPrefix TreeAudit.LineLongControl
open scoped Classical
noncomputable section
variable {n d i j t l B : ℕ} {p : Plan n} {f : Fees p} {b : Tag n}
    {F : Family n} {h : Cube n → ℝ} {h₀ a : ℝ}

def extra (l : ℕ) : ℕ := if 2 ≤ l then 1 else 0

def base (n j B t l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  a*(Tag.width n t l : ℝ)*LinePathSum.cap n j B t i (extra l)

def major (n j B t l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  if i+1=t then
    if l=0 ∨ 2 ≤ l then base n j B t l a i / 2
    else if l=1 ∧ a=1 then 425/100000 else base n j B t l a i
  else if i+2=t ∧ l=1 ∧ a=1 then 72/100000 else base n j B t l a i

def totalMass (n d j B t l : ℕ) (a : ℝ) : ℝ :=
  a*(Tag.width n t l : ℝ) *
    (M n d j * (delta+D j B)*u n t j) *
      (if 2 ≤ l then 1 else ((t:ℝ)+1)/((t:ℝ)+1-j))

def ampOK (p : Plan n) (t : ℕ) (a : ℝ) : Prop :=
  ∀ i, p.start ≤ i → i ≤ t → (∏ k ∈ Ico i t, (p.rule k).amp) ≤ a

theorem major_nn (ha : 0 ≤ a) (n j B t l i : ℕ) :
    0 ≤ major n j B t l a i := by
  have h : 0 ≤ base n j B t l a i :=
    mul_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (LinePathSum.cap_nonneg _ _ _ _ _ _)
  unfold major;split_ifs <;> positivity

theorem final_cap (hn : 650 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n)
    (hg : Z*n ≤ (n:ℝ)-t) (j B e : ℕ) :
    LinePathSum.cap n j B t (t-1) e ≤ LinePathEnd.price 1*H^e := by
  have bound := LinePathEnd.term_price hn hg (by decide : 1 ≤ 1) ht htn e
  unfold LinePathSum.cap
  rw [show t-(t-1)=1 by omega]
  exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
    (nonneg _ _ _)).trans bound

theorem second_cap (hn : 650 ≤ n) (ht : 2 ≤ t) (htn : t ≤ n)
    (hg : Z*n ≤ (n:ℝ)-t) (j B e : ℕ) :
    LinePathSum.cap n j B t (t-2) e ≤ LinePathEnd.price 2*H^e := by
  have bound := LinePathEnd.term_price hn hg (by decide : 1 ≤ 2) ht htn e
  unfold LinePathSum.cap
  rw [show t-(t-2)=2 by omega]
  exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
    (nonneg _ _ _)).trans bound

theorem kernel (spec : Spec d j p f) (data : Data n d j B F h h₀) :
    ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) h i := by
  intro i lo hi
  rw [spec.start] at lo
  rw [spec.stop] at hi
  exact data.kernel i (by omega) _ (spec.room i (mem_Ico.mpr ⟨lo,hi⟩))

theorem width_pos (hb : b ∈ targets p) : 1 ≤ Tag.width n b.due b.length := by
  have h0 := p.space
  have h1 := (valid_tag hb).2.1
  unfold Tag.width;split <;> omega

theorem count_limit (hb : b ∈ targets p) (i : ℕ) (A : Cube n) :
    nBound b i A ≤ Tag.width n b.due b.length * (b.due-i+1) := by
  have hw := width_pos hb
  unfold nBound Tag.endsLimit
  split
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hw)

theorem scale_bound (amp : ampOK p t a) (hi : p.start ≤ i) (ht : i ≤ t) :
    scale p i (t-i) ≤ (2:ℝ)^(t-i)*a / ((n-i).choose (t-i):ℝ) := by
  rw [scale_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (amp i hi ht)
    (by positivity)) (Nat.cast_nonneg _)

theorem dominates (hn : 650 ≤ n) (hg : Z*n ≤ (n:ℝ)-d) (spec : Spec d j p f) (data : Data n d j B F h h₀)
    (hb : b ∈ targets p) (amp : ampOK p b.due a) :
    Dominates p f h F b (major n j B b.due b.length a) := by
  intro i lo hi A ha hreach X hx
  have hAX := Subset.trans (Tag.mem_ends.mp hx).2.1 (b.roof_extends X)
  have hE : (b.roof X).card ≤ d :=
    (Tag.roof_size hb hx).trans_le ((Tag.height_le hb).trans (by rw [spec.stop];omega))
  have ratio := data.ratio A (b.roof X) hAX hE hreach
  have pos := div_nonneg (data.pos _ hE).le (data.pos _ ((card_le_card hAX).trans hE)).le
  have hscale := scale_bound amp lo.le hi.le
  have upper := mul_le_mul hscale ratio pos ((scale_nn _ _ _).trans hscale)
  rw [ha,Tag.roof_size hb hx] at upper
  have hpath := path_nonneg hb (fun y hy => data.pos y
    (hy.trans (by rw [spec.stop];omega))) hx
  have hh : b.height-i=b.due-i+extra b.length := by
    rw [Tag.height,extra,Tag.many_iff hb]
    split_ifs <;> omega
  have force (c : ℝ) (_hc : 0 ≤ c)
      (count : c*(nBound b i A:ℝ) ≤ (Tag.width n b.due b.length:ℝ)*((b.due-i+1:ℕ):ℝ)) :
      c*((nBound b i A:ℝ)*path p h b A X) ≤ base n j B b.due b.length a i := by
    rw [path,ha] at hpath ⊢
    rw [← mul_assoc]
    refine (mul_le_mul count upper hpath (by positivity)).trans ?_
    unfold base LinePathSum.cap u LineLongPrefix.limit
    rw [hh,show b.due+1-i=b.due-i+1 by omega]
    exact le_of_eq (by ring)
  have main : (nBound b i A:ℝ)*path p h b A X ≤ base n j B b.due b.length a i := by
    simpa only [one_mul] using force 1 zero_le_one (by rw [one_mul];exact_mod_cast count_limit hb i A)
  unfold major
  by_cases eq : i+1=b.due
  · rw [if_pos eq]
    by_cases zero : b.length=0 ∨ 2 ≤ b.length
    · left
      rw [if_pos zero]
      have width : 2 ≤ Tag.width n b.due b.length := by
        have := p.space
        have := (valid_tag hb).2.1
        unfold Tag.width;split <;> omega
      have count : 2*nBound b i A ≤ Tag.width n b.due b.length*(b.due-i+1) := by
        unfold nBound Tag.endsLimit
        rw [show b.due-i=1 by omega]
        split <;> omega
      linarith only [force 2 (by norm_num) (by exact_mod_cast count)]
    rw [if_neg zero]
    have zero : b.length ≠ 0 := by omega
    by_cases one : b.length=1 ∧ a=1
    · right;left
      rw [if_pos one]
      have ku : kBound b i A=2 := by
        unfold kBound Tag.childrenLimit
        rw [Tag.width,if_neg zero,one.1]
        split <;> omega
      have u : f.U b=350 := by
        rcases spec.cases b hb with g|g|g
        · exact g.2.2.2.1
        · have := one.1
          rcases g.2.2.2.2.1 with v|v|v <;> omega
        · have := one.1
          have := g.2.1
          omega
      refine ⟨eq,ku,u,main.trans ?_,rfl⟩
      have ht := (valid_tag hb).2.1
      rw [spec.stop] at ht
      have hd : b.due ≤ d := by omega
      have gap := hg.trans (sub_le_sub le_rfl (Nat.cast_le.mpr hd))
      have ct := final_cap hn (by omega : 1≤b.due) (by have := p.space; have := spec.stop; omega) gap j B 0
      unfold base
      rw [Tag.width,if_neg zero,one.1,one.2,Nat.cast_one,one_mul,one_mul,
        show extra 1=0 by decide,show i=b.due-1 by omega]
      exact ct.trans (by norm_num [LinePathEnd.price,Z,H])
    · left;rw [if_neg one];exact main
  · rw [if_neg eq]
    by_cases nxt : i+2=b.due ∧ b.length=1 ∧ a=1
    · right;right
      rw [if_pos nxt]
      have zero : b.length ≠ 0 := by have := nxt.2.1;omega
      have ku : kBound b i A=3 := by
        unfold kBound Tag.childrenLimit
        rw [Tag.width,if_neg zero,nxt.2.1]
        split <;> omega
      have u : f.U b=350 := by
        rcases spec.cases b hb with g|g|g
        · exact g.2.2.2.1
        · have := nxt.2.1
          rcases g.2.2.2.2.1 with v|v|v <;> omega
        · have := nxt.2.1
          have := g.2.1
          omega
      refine ⟨nxt.1,ku,u,main.trans ?_,rfl,?_⟩
      · have ht := (valid_tag hb).2.1
        rw [spec.stop] at ht
        have hd : b.due ≤ d := by omega
        have gap := hg.trans (sub_le_sub le_rfl (Nat.cast_le.mpr hd))
        have ct := second_cap hn (by omega : 2≤b.due)
          (by have := p.space;have := spec.stop;omega) gap j B 0
        unfold base
        rw [Tag.width,if_neg zero,nxt.2.1,nxt.2.2,Nat.cast_one,one_mul,one_mul,
          show extra 1=0 by decide,show i=b.due-2 by omega]
        exact ct.trans (by norm_num [LinePathEnd.price,Z,H,Nat.factorial])
      · rw [if_pos nxt.1,nxt.2.1,nxt.2.2];norm_num
    · left;rw [if_neg nxt];exact main

theorem mass_le (spec : Spec d j p f) (hb : b ∈ targets p)
    (amp : ampOK p b.due a) {w : ℝ} (hw : 0 ≤ w) :
    initialRate p (M n d j * (delta+D j B)) w b.due b.length ≤
      totalMass n d j B b.due b.length a * w := by
  have ht := spec.before b hb
  have hj : j < b.due := by rwa [spec.start] at ht
  have dp := LinePathSum.D_pos j B
  have hR : 0 ≤ M n d j * (delta+D j B) * w := by unfold M delta;positivity
  have sc := scale_bound amp le_rfl ht.le
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sc (by positivity :
      0 ≤ (keyCount n b.due b.length:ℝ)*(reuse p.start b.due b.length:ℝ))) hR)
  rw [spec.start]
  have ha : 0 ≤ a := by
    apply le_trans _ (amp p.start le_rfl ht.le)
    exact prod_nonneg (fun _ _ => (Rule.amp_pos _).le)
  have ee : ((b.due+1-j:ℕ):ℝ) = (b.due:ℝ)+1-j := by
    rw [Nat.cast_sub (by omega),Nat.cast_add_one]
  have ep : 0 < (b.due:ℝ)+1-j := by
    rw [← ee];exact_mod_cast (show 0<b.due+1-j by omega)
  have hbn : b.due ≤ n := (valid_tag hb).2.1.trans (by have := p.space;omega)
  have hc : 0 < ((n-j).choose (b.due-j):ℝ) := by
    exact_mod_cast Nat.choose_pos (show b.due-j ≤ n-j by omega)
  unfold keyCount reuse totalMass Tag.width u
  rw [ee]
  by_cases h2 : 2 ≤ b.length
  · simp only [if_pos h2,if_neg (by omega : b.length ≠ 0),if_neg (by omega : b.length ≠ 1),
      show b.due-j+1=b.due+1-j by omega,ee]
    exact le_of_eq (by ring)
  rcases (by omega : b.length=0 ∨ b.length=1) with h0|h1
  · simp only [h0,if_true,if_neg (by decide : ¬ (2≤0)),Nat.cast_mul,Nat.cast_one]
    have aux : ((n-b.due:ℕ):ℝ)*b.due ≤ ((n-b.due:ℕ):ℝ)*((b.due:ℝ)+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    simp only [mul_one]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right aux (by positivity)) hR)
    exact le_of_eq (by field_simp [ep.ne',hc.ne'];ring)
  · simp only [h1,if_true,if_neg (by decide : ¬ (2≤1)),if_neg (by decide : (1:ℕ)≠0),
      Nat.cast_add_one,Nat.cast_one]
    exact le_of_eq (by field_simp [ep.ne',hc.ne'];ring)


theorem init (hn : 650 ≤ n) (hg : Z*n ≤ (n:ℝ)-d) (spec : Spec d j p f) (data : Data n d j B F h h₀)
    (hb : b ∈ targets p) (ha : 0 ≤ a) (amp : ampOK p b.due a)
    (hd : 0 < den (major n j B b.due b.length a) b.due (f.U b) j) :
    ∑ A ∈ F, f.first h b A ≤
      totalMass n d j B b.due b.length a /
        den (major n j B b.due b.length a) b.due (f.U b) j := by
  let m := major n j B b.due b.length a
  have nonneg : ∀ i, p.start ≤ i → i < b.due → 0 ≤ m i :=
    fun i _ _ => major_nn ha _ _ _ _ _ i
  have hp : 0 < den m b.due (f.U b) p.start := by rw [spec.start];exact hd
  have pos : ∀ X : Cube n, X.card ≤ p.stop → 0 < h X :=
    fun X hx => data.pos X (hx.trans (by rw [spec.stop];omega))
  have base : Realized n p.start F := by rw [spec.start];exact data.realized
  let c := control hb pos nonneg hp (dominates hn hg spec data hb amp)
  let w := coeff m b.due (f.U b) p.start
  have hw : 0 ≤ w := (one_div_pos.mpr hp).le
  have initial (A : Cube n) (_ : A ∈ F) (X : Cube n) (_ : X ∈ b.ends A) :
      c.x p.start A X ≤ w := by
    exact one_div_le_one_div_of_le hp (den_mono nonneg (Nat.le_succ _))
  have pay (E : Cube n) (he : E ∈ b.keys) :
      ∑ A ∈ F.filter (fun A => A ⊆ E), h E/h A * w ≤ M n d j*(delta+D j B)*w := by
    have size : E.card ≤ p.stop := (Tag.key_size hb he).trans_le (Tag.height_le hb)
    have hd' := size.trans (show p.stop ≤ d by rw [spec.stop];omega)
    have l := data.pay E hd'
    have aux := mul_le_mul l data.initial (inv_pos.mpr data.positive).le
      (by unfold M;positivity)
    calc
      _ = ∑ _A ∈ F.filter (fun A => A ⊆ E), h E/h₀*w := by
        exact sum_congr rfl fun A hA => by rw [data.uniform A (mem_filter.mp hA).1]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right aux hw
  have dp := LinePathSum.D_pos j B
  have nn : 0 ≤ M n d j*(delta+D j B)*w := by unfold M delta;positivity
  have hhi := c.initial hb (spec.before b hb) (kernel spec data) pos base nn
    (fun _ => w) (fun _ _ => hw) initial pay
  apply hhi.trans
  refine (mass_le spec hb amp hw).trans ?_
  unfold w coeff m
  rw [spec.start,mul_one_div]

def expense (n d j B t l : ℕ) (a U : ℝ) : ℝ :=
  totalMass n d j B t l a / den (major n j B t l a) t U j

theorem initial_cost (hn : 650 ≤ n) (hg : Z*n ≤ (n:ℝ)-d) (spec : Spec d j p f) (data : Data n d j B F h h₀)
    (hb : b ∈ targets p) (ha : 0 ≤ a) (amp : ampOK p b.due a)
    (hd : 0 < 1/f.U b - (∑ i ∈ Ico j b.due, major n j B b.due b.length a i)/2) :
    f.Q h p.start F b ≤
      Real.exp (expense n d j B b.due b.length a (f.U b)) / f.D b := by
  have base : Realized n p.start F := by rw [spec.start];exact data.realized
  apply (f.exp_first (kernel spec data) hb (spec.before b hb) base).trans
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (init hn hg spec data hb ha amp hd)) (f.pos_D hb).le

end
end TreeAudit.LineLongRate
