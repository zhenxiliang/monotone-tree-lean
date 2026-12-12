import TreeAudit.CompactLongRate

/-! C3-C7. Every active target pays for its population and a strict layer
margin, including the terminal all-neighbor target. -/
namespace TreeAudit.CompactLongSuccess
open Finset TreeAudit.CompactBands TreeAudit.CompactPathScale TreeAudit.Route TreeAudit.CompactLongShape
open TreeAudit.Assemble TreeAudit.CompactEndpoint TreeAudit.LongControl TreeAudit.CompactLongAmp
open TreeAudit.CompactLongPrefix TreeAudit.CompactLongRate
open scoped Classical
noncomputable section
variable {n d i j t l B : ℕ} {p : Plan n} {f : Fees p} {b : Tag n}
    {F : Family n} {h : Cube n → ℝ} {h₀ a U y : ℝ}

structure Context (n d j B : ℕ) : Prop where
  safe : Safe n j B
  low : 700 ≤ d
  large : 900 ≤ n
  upper : d < n
  hp : P < (d:ℝ)/n
  high : 500*d < 387*n
  gap : Z*n ≤ (n:ℝ)-d
  ratio : (2:ℝ)^d/(n.choose d:ℝ) < 336/1000

theorem actual (hd : 700 ≤ d) (safe : Safe (threshold d+1) j B) :
    Context (threshold d+1) d j B := by
  obtain ⟨hp,hu,hn,hr,_⟩ := CompactAsymptotic.bounds_real hd
  obtain ⟨_,high,_⟩ := CompactAsymptotic.location hd
  refine ⟨safe,hd,hn,Nat.lt_succ_of_le (threshold_spec d).1,?_,high,?_,hr⟩
  · exact lt_of_le_of_lt (by norm_num [P] : P ≤ 7665/10000) hp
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
  have h2 : 1533*n < 2000*d := by
    exact_mod_cast (show (1533:ℝ)*n < 2000*d by linarith only [h1])
  unfold t₀;omega

theorem Context.prefix (s : Context n d j B) :
    ∃ F h h₀, Data n d j B F h h₀ :=
  exists_data s.safe (s.start.1.trans (s.start.2.trans (Nat.sub_le _ _)))
    s.upper s.hp.le s.gap

def Paid (n d j B t l : ℕ) (a U y : ℝ) : Prop :=
  0 < den (major n j B t l a) t U j ∧
  saved n d t < Real.log y - expense n d j B t l a U - Real.log (population n t l:ℝ)

theorem split_major (hj : j < t) (n B l : ℕ) (a : ℝ) :
    ∑ i ∈ Ico j t, major n j B t l a i =
    a*(Tag.width n t l:ℝ)*(∑ i ∈ Ico j (t-1), CompactPathSum.cap n j B t i (extra l)) +
    major n j B t l a (t-1) := by
  rw [← sum_Ico_consecutive _ (by omega : j≤t-1) (by omega : t-1≤t)]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_Ico.mp hi
    rw [major,if_neg (by omega : ¬ i+1=t)]
    rfl
  · have eq : Ico (t-1) t = {t-1} := by ext i;rw [mem_Ico,mem_singleton];omega
    rw [eq,sum_singleton]

theorem Context.recent (s : Context n d j B) (ht : d ≤ t+8) : 3*n ≤ 4*t := by
  have hn := s.large
  have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 := (lt_div_iff₀ h0).mp s.hp
  unfold P at h1
  have h2 : 1533*n < 2000*d := by
    exact_mod_cast (show (1533:ℝ)*n < 2000*d by linarith only [h1])
  omega

theorem Context.strict (s : Context n d j B) (ht : t₀ n ≤ t) : j < t := by
  have := s.safe.fits
  have := s.large
  unfold t₀ at ht;omega

theorem single (s : Context n d j B) (hc : early n d t l U y) :
    Paid n d j B t l 1 U y := by
  obtain ⟨ht,ht₀,rfl,rfl,price⟩ := hc
  have lo := s.start.1.trans ht₀
  have hi : t ≤ d-9 := by omega
  have ma := early_bound s.safe s.large s.hp s.upper.le s.ratio ht₀ hi
  have small : totalMass n d j B t 1 1 ≤ (n:ℝ)/10000000 := by
    have z := (start_cost s.safe s.large ht₀ ma).2
    unfold totalMass
    simp only [Tag.width,if_neg (by decide : ¬(1:ℕ)=0),Nat.cast_one,mul_one,
      one_mul,if_neg (by decide : ¬(2:ℕ)≤1)]
    rw [← mul_div_assoc]
    apply z.le.trans
    unfold q
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have sm : ∑ i ∈ Ico j t, major n j B t 1 1 i ≤ 485/100000 := by
    have hh := s.strict ht₀
    rw [split_major hh]
    have last : major n j B t 1 1 (t-1) = 39/10000 := by
      rw [major,if_pos (by omega : t-1+1=t)];norm_num
    rw [last]
    simp only [Tag.width,extra,if_neg (by decide : ¬(1:ℕ)=0),Nat.cast_one,mul_one,
      one_mul,if_neg (by decide : ¬(2:ℕ)≤1)]
    linarith only [CompactPathSum.early s.safe s.large s.hp s.upper.le s.gap s.ratio lo hi]
  have order : 1000*(t+1) ≤ 774*n := by have := s.high;omega
  obtain ⟨pos,save⟩ := CompactBudgets.early s.large order sm small
  refine ⟨pos,?_⟩
  rw [saved,if_pos ht,population,if_neg (by decide : (1:ℕ)≠0),if_pos rfl]
  unfold expense den
  exact save.trans_le (sub_le_sub (sub_le_sub price le_rfl) le_rfl)

theorem case_row (_s : Context n d j B)
    (hc : groups n d t l U y) :
    ∃ w : ℝ, 2 ≤ l ∧ 0 ≤ U ∧ CompactBudgets.Row l U w ∧ q^(d-1-t) ≤ w := by
  obtain ⟨hu,ht,_,_,dis,_⟩ := hc
  rcases dis with ⟨l4,rfl,rfl⟩|⟨l3,rfl,rfl⟩|⟨l2,rfl,rfl⟩
  · refine ⟨q^3,by decide,by norm_num,?_,?_⟩
    · norm_num;exact CompactBudgets.row3
    · exact pow_le_pow_of_le_one (by norm_num [q]) (by norm_num [q]) (by omega)
  · refine ⟨q^2,by decide,by norm_num,?_,?_⟩
    · norm_num;exact CompactBudgets.row5
    · rw [show d-1-t=2 by omega]
  · refine ⟨q,by decide,by norm_num,?_,?_⟩
    · simpa only [Nat.cast_ofNat,q] using CompactBudgets.row12
    · rw [show d-1-t=1 by omega,pow_one]

theorem grouped (s : Context n d j B) (hc : groups n d t l U y) :
    Paid n d j B t l (1092/1000) U y := by
  obtain ⟨w,hl,hu,row,hw⟩ := case_row s hc
  obtain ⟨hup,hlo,ht₀,hspace,_,price⟩ := hc
  have ht : t ≤ d := by omega
  have htn := ht.trans s.upper.le
  have hg : CompactBudgets.z*n ≤ (n:ℝ)-t := by
    rw [show CompactBudgets.z=Z by norm_num [CompactBudgets.z,Z]]
    exact s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr ht))
  let k := d-1-t
  have hk : k ≤ 7 := by unfold k;omega
  have eq : d-1-k=t := by unfold k;omega
  have ma := last_nine s.safe s.large s.hp s.upper.le s.ratio k (by omega)
  rw [eq] at ma
  have mass : totalMass n d j B t l (1092/1000) ≤ CompactBudgets.rr l w*n := by
    have bound := (start_cost s.safe s.large ht₀ ma).1
    unfold totalMass
    rw [Tag.width,if_neg (by omega : l ≠ 0),if_pos hl,mul_one]
    apply (mul_le_mul_of_nonneg_left bound.le (by positivity : 0≤(1092:ℝ)/1000*l)).trans
    have e := mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ l*(n:ℝ) by positivity)
    unfold CompactBudgets.rr CompactBudgets.gamma
    unfold k
    linarith only [e]
  have sm : ∑ i ∈ Ico j t, major n j B t l (1092/1000) i ≤ CompactBudgets.vv l w := by
    have hlow := CompactPathSum.grouped s.safe s.large s.hp s.upper.le s.gap s.ratio hk
    rw [eq] at hlow
    have strict := s.strict ht₀
    have ct := final_cap s.large (by omega : 1 ≤ t) htn
      (s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr ht))) j B 1
    have top : CompactPathSum.cap n j B t (t-1) 1 ≤ 289/10000 :=
      ct.trans (by norm_num [CompactPathEnd.price,H,Z])
    rw [split_major strict,major,if_pos (by omega : t-1+1=t),if_pos (Or.inr hl)]
    unfold base
    simp only [Tag.width,if_neg (by omega : l ≠ 0),extra,if_pos hl,mul_div_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold k at hlow
    linarith only [hlow,hw,top]
  obtain ⟨pos,save⟩ := CompactBudgets.grouped (s.recent hup) s.large htn hg (by omega : 1≤l)
    hspace hu row sm mass
  refine ⟨pos,?_⟩
  rw [saved,if_neg (by omega : ¬ t+9 ≤ d),population,
    if_neg (by omega : l ≠ 0),if_neg (by omega : l ≠ 1),Nat.cast_mul]
  exact save.trans_le (sub_le_sub (sub_le_sub price le_rfl) le_rfl)

theorem terminal (s : Context n d j B) (hc : final n d t l U y) :
    Paid n d j B t l (1174/1000) U y := by
  obtain ⟨rfl,rfl,rfl,price⟩ := hc
  let g : ℝ := ((n-(d-1):ℕ):ℝ)
  have hdn := s.upper
  have hd := s.low
  have ma := last_nine s.safe s.large s.hp s.upper.le s.ratio 0 (by decide)
  rw [Nat.sub_zero,pow_zero,mul_one] at ma
  have mass : totalMass n d j B (d-1) 0 (1174/1000) ≤
      1174/1000*g*(936/10000)*n/(1-(45/1000)) := by
    have ma' : M n d j*u n (d-1) j < 473/10000*n*q^0 := by simpa using ma
    have li := (start_cost s.safe s.large s.start.2 ma').1
    rw [pow_zero,mul_one] at li
    have bound : M n d j * (delta+D j B) * u n (d-1) j * (((d-1:ℕ):ℝ)+1)/
        (((d-1:ℕ):ℝ)+1-j) < 936/10000*n/(1-(45/1000)) := by
      have hj : (1000:ℝ)*j ≤ 45*d := by
        exact_mod_cast (show 1000*j ≤ 45*d by have := s.safe.fixed; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,sub_add_cancel]
      have dp : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
      apply (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith only [mul_lt_mul_of_pos_right li dp,mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg n)]
    unfold totalMass
    rw [Tag.width,if_pos rfl,if_neg (by decide : ¬ 2≤(0:ℕ))]
    rw [mul_assoc,← mul_div_assoc]
    have hg : 0 ≤ g := Nat.cast_nonneg _
    apply (mul_le_mul_of_nonneg_left bound.le
      (show (0:ℝ) ≤ 1174/1000*g by positivity)).trans
    exact le_of_eq (by norm_num;ring)
  have sm : ∑ i ∈ Ico j (d-1), major n j B (d-1) 0 (1174/1000) i ≤
      1174/1000*g*(370/10000) := by
    have strict := s.strict s.start.2
    have ct := final_cap s.large (by omega : 1 ≤ d-1) (by omega : d-1≤n)
      (s.gap.trans (sub_le_sub le_rfl (Nat.cast_le.mpr (Nat.sub_le d 1)))) j B 0
    have top : CompactPathSum.cap n j B (d-1) (d-1-1) 0 ≤ 24/1000 :=
      ct.trans (by norm_num [CompactPathEnd.price,H,Z])
    rw [split_major strict,major,if_pos (by omega : d-1-1+1=d-1),if_pos (Or.inl rfl)]
    unfold base g
    simp only [Tag.width,if_pos rfl,extra,if_neg (by decide : ¬2≤(0:ℕ)),mul_div_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [CompactPathSum.final s.safe s.large s.hp s.upper.le s.gap s.ratio,top]
  have hn : (900:ℝ) ≤ n := by exact_mod_cast s.large
  have hhi := s.high
  have lo : 226/1000*(n:ℝ) ≤ g := by
    unfold g
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast (show 226*n ≤ 1000*(n-(d-1)) by omega)
  have hi : g ≤ 235/1000*n := by
    have hp' := s.hp
    have hn0 : (0:ℝ)<n := by linarith
    rw [lt_div_iff₀ hn0] at hp'
    unfold P at hp'
    unfold g
    rw [Nat.cast_sub (by omega : d-1 ≤ n),Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    linarith only [hn,hp']
  obtain ⟨_,pos,save⟩ := CompactTerminal.all_neighbors hn lo hi sm mass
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
  have late : ampOK p b.due (1174/1000) := by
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

theorem success_actual (hd : 700 ≤ d)
    (safe : Safe (threshold d+1) j B)
    {p : Plan (threshold d+1)} {f : Fees p} (spec : Spec d j p f) :
    ∃ F h h₀, Data (threshold d+1) d j B F h h₀ ∧ Success d p f h F := by
  have s := actual hd safe
  obtain ⟨F,h,h₀,data⟩ := s.prefix
  exact ⟨F,h,h₀,data,success s spec data⟩

end
end TreeAudit.CompactLongSuccess
