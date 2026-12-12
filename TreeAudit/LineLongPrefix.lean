import TreeAudit.LineScore
import TreeAudit.LinePathSum
import TreeAudit.PrefixBridge
import TreeAudit.Route

/-! C2. A single linear prefix, harmonic function and kernel that satisfy
all three envelopes required by C4 and C5. -/
namespace TreeAudit.LineLongPrefix

open TreeAudit.LineBands TreeAudit.LinePathScale TreeAudit.LineEndpoint TreeAudit.Assemble
open TreeAudit.Prefix TreeAudit.LineScore
open TreeAudit.PrefixBridge (Reachable)
open Finset
open scoped Classical
noncomputable section

def limit (j B i t : ℕ) : ℝ :=
  min ((1+D j B/delta)*(1/rho)^(i-j)) (min (H^(t-i)) (1+(1/P)^j/delta))

structure Data (n d j B : ℕ) (F : Family n) (h : Cube n → ℝ) (h₀ : ℝ) : Prop where
  realized : Realized n j F
  positive : 0 < h₀
  pos : ∀ A : Cube n, A.card ≤ d → 0 < h A
  uniform : ∀ A ∈ F, h A = h₀
  initial : h₀⁻¹ ≤ delta + D j B
  pay : ∀ E : Cube n, E.card ≤ d →
    ((F.filter (fun A => A ⊆ E)).card : ℝ) * h E ≤ M n d j
  kernel : ∀ (t : ℕ), t < d → ∀ s : Route.Rule, s.room = ((n-t:ℕ):ℝ)/H →
    Route.Kernel s h t
  step : ∀ (A : Cube n) (x : Fin n), A.card < d → x ∉ A → h (insert x A)/h A ≤ H
  ratio : ∀ A E : Cube n, A ⊆ E → E.card ≤ d → Reachable F A →
    h E / h A ≤ limit j B A.card E.card

variable {n d j B ell : ℕ} {F : Family n} {h : Cube n → ℝ} {h₀ : ℝ}
  {A E : Cube n} {m : ℝ}

theorem by_steps (pos : ∀ A : Cube n, A.card ≤ d → 0 < h A)
    (step : ∀ (A : Cube n) (x : Fin n), A.card < d → x ∉ A → h (insert x A)/h A ≤ H)
    (sub : A ⊆ E) (he : E.card ≤ d) :
    h E/h A ≤ H^(E.card-A.card) := by
  have ha := (card_le_card sub).trans he
  suffices ∀ (v : ℕ) (E : Cube n), A ⊆ E → E.card ≤ d → E.card = A.card+v →
      h E/h A ≤ H^v from this _ E sub he (Nat.add_sub_of_le (card_le_card sub)).symm
  intro v
  induction v with
  | zero =>
    intro X hx hs hh
    have eq : A=X := eq_of_subset_of_card_le hx (by omega)
    rw [← eq,div_self (pos _ ha).ne',pow_zero]
  | succ v ih =>
    intro X hx hs hh
    have hc : 0 < (X \ A).card := by rw [card_sdiff hx];omega
    obtain ⟨x,hx'⟩ := card_pos.mp hc
    obtain ⟨hxin,hxout⟩ := mem_sdiff.mp hx'
    have hsize : (X.erase x).card = A.card+v := by rw [card_erase_of_mem hxin];omega
    have hlt : (X.erase x).card < d := by omega
    have h1 := ih (X.erase x) (subset_erase.mpr ⟨hx,hxout⟩) hlt.le hsize
    have h2 := step (X.erase x) x hlt (not_mem_erase _ _)
    rw [insert_erase hxin] at h2
    have h3 := pos _ hlt.le
    calc
      _ = h (X.erase x) / h A * (h X/h (X.erase x)) := by field_simp [h3.ne', (pos _ ha).ne'];ring
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul h1 h2 (div_nonneg (pos _ hs).le h3.le) (by unfold H; positivity)

theorem kernel_of_step (hdn : d < n)
    (pos : ∀ A : Cube n, A.card ≤ d → 0 < h A)
    (step : ∀ (A : Cube n) (x : Fin n), A.card < d → x ∉ A → h (insert x A)/h A ≤ H)
    (norm : ∀ A : Cube n, A.card < d →
      ∑ y ∈ Aᶜ, h (insert y A) / (((n-A.card:ℕ):ℝ)*h A) = 1)
    (t : ℕ) (ht : t < d) (s : Route.Rule) (room : s.room=((n-t:ℕ):ℝ)/H) :
    Route.Kernel s h t := by
  have ht' := ht.trans hdn
  have hc : s.ceiling (n-t)=H := by
    have hpos : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht'
    have hh : 0 < H := by norm_num [H]
    rw [Route.Rule.ceiling,room]
    field_simp
  refine ⟨ht',?_,?_⟩
  · intro A ha
    rw [← ha]
    exact Route.normalized_of_sum h A (norm A (by omega))
  · intro A ha S
    rw [Route.weight,hc]
    split
    · rename_i hS
      have hs : S.card ≤ d := by rw [(Incidence.mem_upper.mp hS).2];omega
      refine ⟨(div_pos (pos S hs) (pos A (by omega))).le,?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
      exact step _ _ (by omega) (mem_compl.mp hx)
    · exact ⟨le_rfl,by norm_num [H]⟩

theorem upper_cond (hm : 0 < m) (ha : A.card ≤ d) (hdn : d ≤ n) :
    Swap.cond d A (Swap.smoothed F ell delta m) ≤ 1/delta := by
  have hd : 0 < delta := by norm_num [delta]
  have hc : 0 < ((Swap.supersets d A).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (Swap.nonempty_sup ha hdn))
  apply (div_le_iff₀ hc).mpr
  have p (T : Cube n) (_ : T ∈ Swap.supersets d A) :
      (Swap.smoothed F ell delta m T)⁻¹ ≤ 1/delta := by
    rw [one_div]
    apply (inv_le_inv₀ (Swap.smooth_pos F ell hd hm T) hd).mpr
    exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hm).le
      (sum_nonneg (fun _ _ => (Swap.coeff_pos _ _).le)))
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum p

theorem from_mean (hm : 0 < m) (hdn : d ≤ n)
    (ha : A.card ≤ d) (he : E.card ≤ d)
    {W : ℝ} (bound : hatMean F A d ell m ≤ W) :
    Swap.cond d E (Swap.smoothed F ell delta m) /
      Swap.cond d A (Swap.smoothed F ell delta m) ≤ 1+W/delta := by
  have hd : 0 < delta := by norm_num [delta]
  have hp := Swap.smooth_pos F ell hd hm
  have hi := Swap.cond_inverse hp
    (add_pos_of_pos_of_nonneg hd (hatMean_nonneg F A d ell hm)) ha hdn
    (sum_smoothed F ell delta m ha hdn).le
  rw [div_eq_mul_inv]
  apply le_trans (mul_le_mul (upper_cond hm he hdn) hi
    (inv_pos.mpr (Swap.cond_pos hp ha hdn)).le (by positivity))
  have th := mul_le_mul_of_nonneg_left (add_le_add (le_refl delta) bound)
    (by positivity : (0:ℝ) ≤ 1/delta)
  calc
    _ ≤ 1/delta * (delta+W) := th
    _ = _ := by field_simp


theorem smoothed_step {A : Cube n} {x : Fin n} (T : Family n)
    (hdn : d < n) (hg : Z*n ≤ (n:ℝ)-d) (ha : A.card < d) (hx : x ∉ A)
    (hδ : 0 < delta) (hm : 0 < m) :
    Swap.cond d (insert x A) (Swap.smoothed T (smooth n) delta m) /
      Swap.cond d A (Swap.smoothed T (smooth n) delta m) ≤ H := by
  apply (Swap.smooth_transition T (smooth n) hδ hm ha hdn hx).trans
  let g := ((n-A.card:ℕ):ℝ)
  let r := ((n-d:ℕ):ℝ)
  let L := (smooth n:ℝ)
  have rp : 0 < r := by unfold r;exact_mod_cast Nat.sub_pos_of_lt hdn
  have gr : r ≤ g := by
    unfold r g;exact_mod_cast (show n-d ≤ n-A.card by omega)
  have lr : 100*L ≤ 20*r := by
    have hl : 10000*L ≤ (458:ℝ)*n := by
      unfold L
      exact_mod_cast (show 10000*smooth n ≤ 458*n by unfold smooth;omega)
    unfold r
    rw [Nat.cast_sub hdn.le]
    unfold Z at hg
    linarith only [hl,hg,Nat.cast_nonneg (α:=ℝ) n]
  have q : L*r/(r+L) ≤ 20/120*r := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg rp (Nat.cast_nonneg _))).mpr
    linarith only [mul_le_mul_of_nonneg_right lr rp.le]
  change g/(g-L*r/(r+L)) ≤ 120/100
  apply (div_le_iff₀ (by linarith only [gr,rp,q])).mpr
  linarith only [gr,q]

theorem forced (safe : Safe n j B)
    (good : Good n j d (smooth n) delta (M n d j) (M n d j * D j B) F h₀)
    (hp : P ≤ (d:ℝ)/n) (hm : 0 < M n d j) (reach : Reachable F A)
    (ha : A.card ≤ d) (hdn : d<n) :
    hatMean F A d (smooth n) (M n d j) ≤ D j B * (1/rho)^(A.card-j) := by
  have hn := safe.size
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have lo := (le_div_iff₀ hn0).mp hp
  have rho0 : 0<rho := by norm_num [rho]
  have D0 : 0<D j B := by norm_num [D]
  obtain ⟨X,hX,hsub⟩ := reach
  have hx := (realized_info good.realized).1 X hX
  have hj : j ≤ A.card := by rw [←hx];exact card_le_card hsub
  have forced := good.forced X hX (A \ X) disjoint_sdiff (by rw [card_sdiff hsub,hx];omega)
  rw [union_sdiff_of_subset hsub,card_sdiff hsub,hx,mul_div_cancel_left₀ _ hm.ne'] at forced
  refine forced.trans ?_
  rcases le_or_gt A.card (pivot n) with small|large
  · refine (min_le_right _ _).trans ?_
    have XI (v : ℕ) (hv : j+v ≤ A.card) : Forced.xi (n-j) (d-j) v ≤ (1/rho)^v := by
      induction v with
      | zero => simp [Forced.xi]
      | succ v ih =>
        have hv' : v < d-j := by omega
        have hr : ((n-j-v:ℕ):ℝ)/((d-j-v:ℕ):ℝ) ≤ 1/rho := by
          apply (div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) rho0).mpr
          have h : (1000:ℝ)*(j+v:ℕ) ≤ 130*n :=
            by exact_mod_cast (show 1000*(j+v) ≤ 130*n by unfold pivot at small;omega)
          rw [Nat.sub_sub,Nat.sub_sub,Nat.cast_sub (by omega : j+v≤n),Nat.cast_sub (by omega)]
          unfold P at lo;unfold rho
          linarith only [lo,h,Nat.cast_nonneg (α:=ℝ) n]
        rw [Forced.xi_next (by omega) hv',mul_div_assoc,pow_succ]
        exact mul_le_mul (ih (by omega)) hr (by positivity) (by positivity)
    have up := XI (A.card-j) (by omega)
    have aux : (1:ℝ) ≤ (1/rho)^(A.card-j) := one_le_pow₀ (by norm_num [rho])
    rw [mul_comm _ ((D j B):ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [up,aux]) D0.le
  · refine (min_le_left _ _).trans ?_
    have big : 53 ≤ A.card-j := by have := safe.fixed;unfold pivot at large;omega
    unfold M
    rw [← div_pow,show (2:ℝ)/(2*((d:ℝ)/n)) = 1/((d:ℝ)/n) by
      have hd' : 0 < (d:ℝ) := by unfold P at lo;linarith
      field_simp;ring]
    apply (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num [P]) hp) j).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 1/rho by norm_num [rho]) big) D0.le)
    rw [safe.fixed]; norm_num [D,P,rho]

set_option maxHeartbeats 350000 in
theorem exists_data (safe : Safe n j B) (hj : j ≤ d) (hdn : d < n)
    (hp : P ≤ (d:ℝ)/n) (hg : Z*n ≤ (n:ℝ)-d) :
    ∃ F h h₀, Data n d j B F h h₀ := by
  let q := SpectralFixed.widths j width
  have hq (i : Fin j) : 0 < q i := by unfold q SpectralFixed.widths width;split <;>omega
  obtain ⟨e⟩ := blocks_exist (q:=q) safe.slot_sum
  obtain ⟨a,ha⟩ := exists_table n d (smooth n) q
  rw [tableMean_eq] at ha
  have hj0 : 0 < j := by have := safe.jmin;omega
  have hd0 : 0 < d := by omega
  have hn : 0 < n := by omega
  have hjn : 2*j ≤ n := by have := safe.fits;omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hm : 0 < M n d j := by unfold M;positivity
  have hδ : 0 < delta := by norm_num [delta]
  have hpi : 768*n ≤ 1000*d := by
    have eq := (le_div_iff₀ hn').mp hp
    unfold P at eq
    exact_mod_cast (show (768:ℝ)*n ≤ 1000*d by linarith only [eq])
  have hu : 1000*d ≤ 771*n := by
    unfold Z at hg
    exact_mod_cast (show (1000:ℝ)*d ≤ 771*n by linarith only [hg])
  have moment := ha.trans (spectral_up safe hpi hu)
  change Prefix.moment _ _ _ _ ≤ M n d j * D j B at moment
  have good := good_of_moment e a hq hn hjn hj hdn.le (smooth n) hδ hm moment
  let T := family e a
  let ell := smooth n
  let W := Swap.smoothed T ell delta (M n d j)
  let w := fun X : Cube n => Swap.cond d X W
  have hy (A : Cube n) (ha : A.card ≤ d) : 0 < w A :=
    Swap.cond_pos (Swap.smooth_pos T ell hδ hm) ha hdn.le
  have hs (A : Cube n) (x : Fin n) (ha : A.card < d) (hx : x ∉ A) :
      w (insert x A)/w A ≤ H :=
    smoothed_step T hdn hg ha hx hδ hm
  refine ⟨T,w,w (node e a 0),good.realized,good.positive,hy,good.uniform,?_,?_,?_,hs,?_⟩
  · have bh := good.inverse
    rw [mul_div_cancel_left₀ _ hm.ne'] at bh
    exact bh
  · intro E he
    have hy' : 0 < delta * w E := mul_pos hδ (hy E he)
    exact (Swap.smooth_pay T ell hδ hm he hdn.le).trans
      (mul_le_of_le_one_right hm.le (sub_le_self _ hy'.le))
  · exact kernel_of_step hdn hy hs
      (fun _ hlt => Swap.row_sum (Swap.smooth_pos T ell hδ hm) hlt hdn)
  · intro A E sub he reach
    have ha := (card_le_card sub).trans he
    unfold limit
    refine le_min ?_ (le_min (by_steps hy hs sub he) ?_)
    · have hm₁ := forced safe good hp hm reach ha hdn
      have cmp := from_mean (A:=A) (E:=E) (F:=T) (ell:=smooth n)
        (W:=D j B * (1/rho)^(A.card-j)) hm hdn.le ha he hm₁
      refine cmp.trans ?_
      have hh : (1:ℝ) ≤ (1/rho)^(A.card-j) :=
        one_le_pow₀ (by norm_num [rho])
      rw [mul_div_right_comm,add_mul,one_mul]
      exact add_le_add hh le_rfl
    · have cmp := from_mean (A:=A) (E:=E) (F:=T) (ell:=ell)
        (W:=(T.card:ℝ)/M n d j) hm hdn.le ha he (hatMean_max T A d ell hm ha hdn.le)
      refine cmp.trans ?_
      have ct : T.card=2^j := (realized_info good.realized).2
      rw [ct,Nat.cast_pow,Nat.cast_ofNat]
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ hδ.le
      unfold M
      rw [← div_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [show (2:ℝ)/(2*((d:ℝ)/n)) = 1/((d:ℝ)/n) by field_simp;ring]
      exact one_div_le_one_div_of_le (by norm_num [P]) hp

end
end TreeAudit.LineLongPrefix
