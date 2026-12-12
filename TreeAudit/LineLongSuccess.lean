import TreeAudit.LineLongRate

/-! C3-C7. Every active target pays for its population and a strict layer
margin, including the terminal all-neighbor target. -/
namespace TreeAudit.LineLongSuccess
open Finset TreeAudit.LineBands TreeAudit.LinePathScale TreeAudit.Route TreeAudit.LineLongShape
open TreeAudit.Assemble TreeAudit.LineEndpoint TreeAudit.LongControl TreeAudit.LineLongAmp
open TreeAudit.LineLongPrefix TreeAudit.LineLongRate
open scoped Classical
noncomputable section
variable {n d i j t l B : ℕ} {p : Plan n} {f : Fees p} {b : Tag n}
    {F : Family n} {h : Cube n → ℝ} {h₀ a U y : ℝ}

structure Context (n d j B : ℕ) : Prop where
  safe : Safe n j B
  low : 500 ≤ d
  large : 650 ≤ n
  upper : d < n
  hp : P < (d:ℝ)/n
  high : 1000*d < 771*n
  gap : Z*n ≤ (n:ℝ)-d
  ratio : (2:ℝ)^d/(n.choose d:ℝ) < 325/1000

theorem actual (hd : 500 ≤ d) (he : d ≤ 699) (safe : Safe (threshold d+1) j B) :
    Context (threshold d+1) d j B := by
  obtain ⟨hp,hu,hn,hr,_⟩ := LineAsymptotic.bounds_real hd he
  obtain ⟨_,high,_⟩ := LineAsymptotic.location hd he
  refine ⟨safe,hd,hn,Nat.lt_succ_of_le (threshold_spec d).1,?_,high,?_,hr⟩
  · exact lt_of_le_of_lt (by norm_num [P] : P ≤ 768/1000) hp
  · have h0 : (0:ℝ) < ((threshold d+1:ℕ):ℝ) := by positivity
    have aux := (div_lt_iff₀ h0).mp hu
    unfold Z
    linarith only [aux]

theorem Context.start (s : Context n d j B) : j ≤ t₀ n ∧ t₀ n ≤ d-1 := by
  have a := s.safe.fits
  have hn := s.large
  have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 := (lt_div_iff₀ h0).mp s.hp
  unfold P at h1
  have h2 : 768*n < 1000*d := by
    exact_mod_cast (show (768:ℝ)*n < 1000*d by linarith only [h1])
  unfold t₀;omega

theorem Context.prefix (s : Context n d j B) :
    ∃ F h h₀, Data n d j B F h h₀ :=
  exists_data s.safe (s.start.1.trans (s.start.2.trans (Nat.sub_le _ _)))
    s.upper s.hp.le s.gap

def Paid (n d j B t l : ℕ) (a U y : ℝ) : Prop :=
  0 < den (major n j B t l a) t U j ∧
  saved n d t < Real.log y - expense n d j B t l a U - Real.log (population n t l:ℝ)

theorem split_major (hj : j+2 ≤ t) (n B l : ℕ) (a : ℝ) :
    ∑ i ∈ Ico j t, major n j B t l a i =
    a*(Tag.width n t l:ℝ)*(∑ i ∈ Ico j (t-2), LinePathSum.cap n j B t i (extra l)) +
    (if l=1 ∧ a=1 then 72/100000 else base n j B t l a (t-2)) +
    major n j B t l a (t-1) := by
  rw [← sum_Ico_consecutive _ (by omega : j≤t-1) (by omega : t-1≤t),
      ← sum_Ico_consecutive _ (by omega : j≤t-2) (by omega : t-2≤t-1)]
  congr 1
  · congr 1
    · rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_Ico.mp hi
      rw [major,if_neg (by omega : ¬ i+1=t),if_neg (by omega : ¬ (i+2=t ∧ l=1 ∧ a=1))]
      rfl
    · have eq : Ico (t-2) (t-1) = {t-2} := by ext i;rw [mem_Ico,mem_singleton];omega
      simp only [eq,sum_singleton,major,if_neg (by omega : ¬ t-2+1=t),
        show t-2+2=t by omega,eq_self,true_and]
  · have eq : Ico (t-1) t = {t-1} := by ext i;rw [mem_Ico,mem_singleton];omega
    rw [eq,sum_singleton]

theorem Context.recent (s : Context n d j B) (ht : d ≤ t+8) : 755*n ≤ 1000*t := by
  have hn := s.large
  have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 := (lt_div_iff₀ h0).mp s.hp
  unfold P at h1
  have h2 : 768*n < 1000*d := by
    exact_mod_cast (show (768:ℝ)*n < 1000*d by linarith only [h1])
  omega

theorem Context.strict (s : Context n d j B) (ht : t₀ n ≤ t) : j+2 ≤ t := by
  have := s.safe.fits
  have := s.large
  unfold t₀ at ht;omega

theorem single (s : Context n d j B) (hc : early n d t l U y) :
    Paid n d j B t l 1 U y := by
  obtain ⟨ht,ht₀,rfl,rfl,price⟩ := hc
  have lo := s.start.1.trans ht₀
  have hi : t ≤ d-9 := by omega
  have ma := early_bound s.safe s.large s.hp s.upper.le s.ratio ht₀ hi
  have small : totalMass n d j B t 1 1 ≤ (n:ℝ)/8000000 := by
    have z := (start_cost s.safe s.large ht₀ ma).2
    unfold totalMass
    simp only [Tag.width,if_neg (by decide : ¬(1:ℕ)=0),Nat.cast_one,mul_one,
      one_mul,if_neg (by decide : ¬(2:ℕ)≤1)]
    rw [← mul_div_assoc]
    apply z.le.trans
    unfold q
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have sm : ∑ i ∈ Ico j t, major n j B t 1 1 i ≤ 514/100000 := by
    have hh := s.strict ht₀
    rw [split_major hh]
    have last : major n j B t 1 1 (t-1) = 425/100000 := by
      rw [major,if_pos (by omega : t-1+1=t)];norm_num
    rw [last,if_pos ⟨rfl,rfl⟩]
    simp only [Tag.width,extra,if_neg (by decide : ¬(1:ℕ)=0),Nat.cast_one,mul_one,
      one_mul,if_neg (by decide : ¬(2:ℕ)≤1)]
    linarith only [LinePathSum.early s.safe s.large s.hp s.upper.le s.gap s.ratio lo hi]
  have order : 1000*(t+1) ≤ 771*n := by have := s.high;omega
  obtain ⟨pos,save⟩ := LineBudgets.early s.large order sm small
  refine ⟨pos,?_⟩
  rw [saved,if_pos ht,population,if_neg (by decide : (1:ℕ)≠0),if_pos rfl]
  unfold expense den
  exact save.trans_le (sub_le_sub (sub_le_sub price le_rfl) le_rfl)

theorem case_row (_s : Context n d j B)
    (hc : groups n d t l U y) :
    ∃ w : ℝ, 2 ≤ l ∧ 0 ≤ U ∧ LineBudgets.Row l U w ∧ q^(d-1-t) ≤ w := by
  obtain ⟨hu,ht,_,_,dis,_⟩ := hc
  rcases dis with ⟨l4,rfl,rfl⟩|⟨l3,rfl,rfl⟩|⟨l2,rfl,rfl⟩
  · refine ⟨q^3,by decide,by norm_num,?_,?_⟩
    · norm_num;exact LineBudgets.row3
    · exact pow_le_pow_of_le_one (by norm_num [q]) (by norm_num [q]) (by omega)
  · refine ⟨q^2,by decide,by norm_num,?_,?_⟩
    · norm_num;exact LineBudgets.row4
    · rw [show d-1-t=2 by omega]
  · refine ⟨q,by decide,by norm_num,?_,?_⟩
    · simpa only [Nat.cast_ofNat,q] using LineBudgets.row14
    · rw [show d-1-t=1 by omega,pow_one]

theorem grouped (s : Context n d j B) (hc : groups n d t l U y) :
    Paid n d j B t l (1119/1000) U y := by
  obtain ⟨w,hl,hu,row,hw⟩ := case_row s hc
  obtain ⟨hup,hlo,ht₀,hspace,dis,price⟩ := hc
  have ht : t ≤ d := by omega
  have htn := ht.trans s.upper.le
  have hg : LineBudgets.z*n ≤ (n:ℝ)-t := by
    rw [show LineBudgets.z=Z by norm_num [LineBudgets.z,Z]]
    exact s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr ht))
  let k := d-1-t
  have hk : k ≤ 7 := by unfold k;omega
  have eq : d-1-k=t := by unfold k;omega
  have ma := last_nine s.safe s.large s.hp s.upper.le s.ratio k (by omega)
  rw [eq] at ma
  have mass : totalMass n d j B t l (1119/1000) ≤ LineBudgets.rr l w*n := by
    have bound : M n d j * (delta+D j B) * u n t j ≤
        924/10000*n * (if (l:ℝ)=14 then 164/1000 else w) := by
      split
      · rename_i h14
        have el : l=14 := by exact_mod_cast h14
        have eqt : t=d-2 := by rcases dis with v|v|v <;>omega
        have hd := s.low
        have back := back_first s.safe s.large s.hp (by omega : d ≤ d-1+1) (by have := s.upper;omega)
        rw [show d-1-1=t by omega] at back
        have endb := end_bound s.safe s.large s.hp s.upper.le s.ratio
        have mu : 0 ≤ M n d j := by unfold M;positivity
        have prod := mul_le_mul_of_nonneg_left back mu
        have aux := mul_le_mul_of_nonneg_left s.safe.mean
          (mul_nonneg mu (nonneg n t j))
        unfold delta
        linarith only [endb,prod,aux,Nat.cast_nonneg (α:=ℝ) n]
      · exact (start_cost s.safe s.large ht₀ ma).1.le.trans
          (mul_le_mul_of_nonneg_left hw (by positivity))
    unfold totalMass
    rw [Tag.width,if_neg (by omega : l ≠ 0),if_pos hl,mul_one]
    apply (mul_le_mul_of_nonneg_left bound (by positivity : 0≤(1119:ℝ)/1000*l)).trans
    unfold LineBudgets.rr LineBudgets.gamma
    exact le_of_eq (by ring)
  have sm : ∑ i ∈ Ico j t, major n j B t l (1119/1000) i ≤ LineBudgets.vv l w := by
    have hlow := LinePathSum.grouped s.safe s.large s.hp s.upper.le s.gap s.ratio hk
    rw [eq] at hlow
    have strict := s.strict ht₀
    have ct := final_cap s.large (by omega : 1 ≤ t) htn
      (s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr ht))) j B 1
    have ct2 := second_cap s.large (by omega : 2 ≤ t) htn
      (s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr ht))) j B 1
    have top : LinePathSum.cap n j B t (t-1) 1 ≤ 388/10000 :=
      ct.trans (by norm_num [LinePathEnd.price,H,Z,Nat.factorial])
    have top2 : LinePathSum.cap n j B t (t-2) 1 ≤ 188/100000 :=
      ct2.trans (by norm_num [LinePathEnd.price,H,Z,Nat.factorial])
    rw [split_major strict,if_neg (by omega : ¬ (l=1 ∧ (1119:ℝ)/1000=1)),
      major,if_pos (by omega : t-1+1=t),if_pos (Or.inr hl)]
    unfold base
    simp only [Tag.width,if_neg (by omega : l ≠ 0),extra,if_pos hl,mul_div_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold k at hlow
    linarith only [hlow,hw,top,top2]
  obtain ⟨pos,save⟩ := LineBudgets.grouped (s.recent hup) s.large htn hg (by omega : 1≤l)
    hspace hu row sm mass
  refine ⟨pos,?_⟩
  rw [saved,if_neg (by omega : ¬ t+9 ≤ d),population,
    if_neg (by omega : l ≠ 0),if_neg (by omega : l ≠ 1),Nat.cast_mul]
  exact save.trans_le (sub_le_sub (sub_le_sub price le_rfl) le_rfl)

theorem terminal (s : Context n d j B) (hc : final n d t l U y) :
    Paid n d j B t l (1270/1000) U y := by
  obtain ⟨rfl,rfl,rfl,price⟩ := hc
  let g : ℝ := ((n-(d-1):ℕ):ℝ)
  have hdn := s.upper
  have hd := s.low
  have ma := last_nine s.safe s.large s.hp s.upper.le s.ratio 0 (by decide)
  rw [Nat.sub_zero,pow_zero,mul_one] at ma
  have mass : totalMass n d j B (d-1) 0 (1270/1000) ≤
      1270/1000*g*(924/10000)*n/(1-(63/1000)) := by
    have ma' : M n d j*u n (d-1) j < 494/10000*n*q^0 := by simpa using ma
    have li := (start_cost s.safe s.large s.start.2 ma').1
    rw [pow_zero,mul_one] at li
    have bound : M n d j * (delta+D j B) * u n (d-1) j * (((d-1:ℕ):ℝ)+1)/
        (((d-1:ℕ):ℝ)+1-j) < 924/10000*n/(1-(63/1000)) := by
      have hj : (1000:ℝ)*j ≤ 63*d := by
        exact_mod_cast (show 1000*j ≤ 63*d by have := s.safe.fixed; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,sub_add_cancel]
      have dp : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
      apply (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith only [mul_lt_mul_of_pos_right li dp,mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg n)]
    unfold totalMass
    rw [Tag.width,if_pos rfl,if_neg (by decide : ¬ 2≤(0:ℕ))]
    rw [mul_assoc,← mul_div_assoc]
    have hg : 0 ≤ g := Nat.cast_nonneg _
    apply (mul_le_mul_of_nonneg_left bound.le
      (show (0:ℝ) ≤ 1270/1000*g by positivity)).trans
    exact le_of_eq (by norm_num;ring)
  have sm : ∑ i ∈ Ico j (d-1), major n j B (d-1) 0 (1270/1000) i ≤
      1270/1000*g*(420/10000) := by
    have strict := s.strict s.start.2
    have ct := final_cap s.large (by omega : 1 ≤ d-1) (by omega : d-1≤n)
      (s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr (Nat.sub_le d 1)))) j B 0
    have ct2 := second_cap s.large (by omega : 2 ≤ d-1) (by omega : d-1≤n)
      (s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr (Nat.sub_le d 1)))) j B 0
    have top : LinePathSum.cap n j B (d-1) (d-1-1) 0 ≤ 324/10000 :=
      ct.trans (by norm_num [LinePathEnd.price,H,Z,Nat.factorial])
    have top2 : LinePathSum.cap n j B (d-1) (d-1-2) 0 ≤ 156/100000 :=
      ct2.trans (by norm_num [LinePathEnd.price,H,Z,Nat.factorial])
    rw [split_major strict,if_neg (by norm_num : ¬ ((0:ℕ)=1 ∧ (1270:ℝ)/1000=1)),
      major,if_pos (by omega : d-1-1+1=d-1),if_pos (Or.inl rfl)]
    unfold base g
    simp only [Tag.width,if_pos rfl,extra,if_neg (by decide : ¬2≤(0:ℕ)),mul_div_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [LinePathSum.final s.safe s.large s.hp s.upper.le s.gap s.ratio,top,top2]
  have hn : (650:ℝ) ≤ n := by exact_mod_cast s.large
  have hhi := s.high
  have lo : 229/1000*(n:ℝ) ≤ g := by
    unfold g
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast (show 229*n ≤ 1000*(n-(d-1)) by omega)
  have hi : g ≤ 234/1000*n := by
    have hp' := s.hp
    have hn0 : (0:ℝ)<n := by linarith
    rw [lt_div_iff₀ hn0] at hp'
    unfold P at hp'
    unfold g
    rw [Nat.cast_sub (by omega : d-1 ≤ n),Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    linarith only [hn,hp']
  obtain ⟨_,pos,save⟩ := LineTerminal.all_neighbors hn lo hi sm mass
  have price' : 0 < (n.choose (d-1):ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨pos,?_⟩
  rw [saved,if_neg (by omega : ¬ d-1+9 ≤ d),population,if_pos rfl]
  unfold expense den
  dsimp only [g] at save
  rw [Real.log_div price'.ne' (by norm_num)] at price
  linarith only [save,price,hn,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

theorem success (s : Context n d j B) (spec : Spec d j p f)
    (data : Data n d j B F h h₀) : Success d p f h F := by
  intro b hb
  have pack (a : ℝ) (ha : 0 ≤ a) (amp : ampOK p b.due a)
      (paid : Paid n d j B b.due b.length a (f.U b) (f.D b)) :
      ∃ R : ℝ, f.Q h p.start F b ≤ Real.exp R / f.D b ∧
        saved n d b.due < Real.log (f.D b) - R - Real.log (population n b.due b.length:ℝ) :=
    ⟨_,initial_cost s.large s.gap spec data hb ha amp paid.1,paid.2⟩
  have late : ampOK p b.due (1270/1000) := by
    intro i lo _
    rw [spec.start] at lo
    have hi := (valid_tag hb).2.1
    rw [spec.stop] at hi
    exact amp_bound spec s.large s.gap lo hi
  rcases spec.cases b hb with h1|h2|h3
  · refine pack 1 zero_le_one ?_ (single s h1)
    intro i lo _
    rw [spec.start] at lo
    exact (amp_early spec lo h1.1).le
  · refine pack _ (by norm_num) ?_ (grouped s h2)
    intro i lo _
    rw [spec.start] at lo
    exact group_bound spec s.large s.gap lo (by have := h2.2.1; omega)
  · exact pack _ (by norm_num) late (terminal s h3)

theorem success_actual (hd : 500 ≤ d) (he : d ≤ 699)
    (safe : Safe (threshold d+1) j B)
    {p : Plan (threshold d+1)} {f : Fees p} (spec : Spec d j p f) :
    ∃ F h h₀, Data (threshold d+1) d j B F h h₀ ∧ Success d p f h F := by
  have s := actual hd he safe
  obtain ⟨F,h,h₀,data⟩ := s.prefix
  exact ⟨F,h,h₀,data,success s spec data⟩

end
end TreeAudit.LineLongSuccess
