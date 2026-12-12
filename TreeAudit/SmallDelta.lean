import TreeAudit.LineHall

/-! The exact discrete derivative of the terminal binomial sum. The
contribution from four terms suffices when n ≥ 375 and g/n ≥ 229/1000. -/
namespace TreeAudit.SmallHall
open Finset Candidate
noncomputable section
variable {n g x k : ℕ}

def weight (x g k : ℕ) :=
  ((x+1).choose k:ℝ)/(((x+1:ℕ):ℝ)*(x.choose (g-1):ℝ))

theorem term (hx : g ≤ x) (hk : k < g) :
    (x.choose k:ℝ)/(x.choose (g-1):ℝ) -
      ((x+1).choose k:ℝ)/((x+1).choose (g-1):ℝ) =
      ((g-1-k:ℕ):ℝ)*weight x g k := by
  have d : (0:ℝ) < x.choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have e : (0:ℝ) < (x+1).choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have id (i) :
      ((x+1:ℕ):ℝ) * (x.choose i:ℝ) =
      ((x+1).choose i:ℝ) * ((x+1-i:ℕ):ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.choose_mul_succ_eq x i
  have t : (x.choose k:ℝ)/(x.choose (g-1):ℝ) =
      ((x+1-k:ℕ):ℝ) * weight x g k := by
    rw [weight,←mul_div_assoc,div_eq_div_iff d.ne' (by positivity)]
    rw [←mul_assoc,mul_comm _ ((x+1:ℕ):ℝ),id k,mul_comm ((x+1).choose k:ℝ)]
  have s : ((x+1).choose k:ℝ)/((x+1).choose (g-1):ℝ) =
      ((x+1-(g-1):ℕ):ℝ) * weight x g k := by
    rw [weight,id (g-1),←mul_div_assoc,div_eq_div_iff e.ne' (by
      exact mul_ne_zero e.ne' (by exact_mod_cast (show x+1-(g-1)≠0 by omega)))]
    ring
  rw [t,s,←sub_mul,←Nat.cast_sub (by omega : x+1-(g-1) ≤ x+1-k)]
  rw [show x+1-k-(x+1-(g-1))=g-1-k by omega]

theorem step (hn : 375 ≤ n) (hg : 229*n ≤ 1000*g) (ht : x < n)
    (lo : g-4 ≤ k) (hi : k ≤ x) :
    11/40*weight x g k ≤ weight x g (k-1) := by
  have hk : 1 ≤ k := by omega
  have h := Nat.choose_succ_right_eq (x+1) (k-1)
  rw [Nat.sub_add_cancel hk] at h
  have eq : ((x+1).choose k:ℝ)*k =
      ((x+1).choose (k-1):ℝ) * ((x+1-(k-1):ℕ):ℝ) := by exact_mod_cast h
  have p : (0:ℝ) < (x+1-(k-1):ℕ) := Nat.cast_pos.mpr (by omega)
  have r : 11/40*((x+1-(k-1):ℕ):ℝ) ≤ k := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
    exact_mod_cast (show 11*(x+1-(k-1)) ≤ k*40 by omega)
  rw [weight,weight,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ p
  rw [←eq,mul_comm (11/40:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)

theorem four (hn : 375 ≤ n) (hg : 229*n ≤ 1000*g) (hx : g ≤ x) (ht : x<n) :
    186/100*weight x g (g-2) ≤ ratio true x g - ratio true (x+1) g := by
  have eq : ratio true x g - ratio true (x+1) g =
      ∑ k ∈ range g, ((g-1-k:ℕ):ℝ)*weight x g k := by
    simp only [ratio,numerator,denominator,if_true,Nat.cast_sum,sum_div,←sum_sub_distrib]
    exact sum_congr rfl (fun k h => term hx (mem_range.mp h))
  rw [eq]
  let f := fun k => ((g-1-k:ℕ):ℝ)*weight x g k
  have nn (k : ℕ) : 0 ≤ weight x g k := by unfold weight;positivity
  have bound : 0 ≤ ∑ k ∈ range (g-5), f k :=
    sum_nonneg (fun k _ => mul_nonneg (by positivity) (nn k))
  have expand : (∑ k ∈ range g, f k) =
      (∑ k ∈ range (g-5), f k) + f (g-5) + f (g-4) + f (g-3) + f (g-2) + f (g-1) := by
    nth_rw 1 [show g=g-5+1+1+1+1+1 by omega]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
    simp only [show g-5+1=g-4 by omega,show g-5+2=g-3 by omega,
      show g-5+3=g-2 by omega,show g-5+4=g-1 by omega]
  have e1 := step (k:=g-2) hn hg ht (by omega) (by omega)
  have e2 := step (k:=g-3) hn hg ht (by omega) (by omega)
  have e3 := step (k:=g-4) hn hg ht le_rfl (by omega)
  rw [show g-2-1=g-3 by omega] at e1
  rw [show g-3-1=g-4 by omega] at e2
  rw [show g-4-1=g-5 by omega] at e3
  change _ ≤ ∑ k ∈ range g, f k
  rw [expand]
  simp only [f,show g-1-(g-5)=4 by omega,show g-1-(g-4)=3 by omega,
    show g-1-(g-3)=2 by omega,show g-1-(g-2)=1 by omega,Nat.sub_self,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] at bound ⊢
  linarith only [e1,e2,e3,bound,nn (g-2)]

theorem delta (hn : 375 ≤ n) (hg : 229*n ≤ 1000*g) (hx : g ≤ x) (ht : x<n) :
    let A := ((x-g+1:ℕ):ℝ)
    186/100*(((g:ℝ)-1)/((A+1)*(A+2))) ≤ ratio true x g - ratio true (x+1) g := by
  intro A
  have t := term (k:=g-2) hx (by omega)
  rw [LineHall.near_ratio (by omega) hx,LineHall.near_ratio (by omega) (hx.trans (Nat.le_succ _)),
    show x+1-g+1=x-g+1+1 by omega, Nat.cast_add_one ((x-g)+1),
    show g-1-(g-2)=1 by omega,Nat.cast_one,one_mul] at t
  apply le_trans _ (four hn hg hx ht)
  rw [←t]
  apply le_of_eq
  change _ = 186/100 * (((g:ℝ)-1)/(A+1) - ((g:ℝ)-1)/(A+1+1))
  have ha : 0 ≤ A := Nat.cast_nonneg _
  rw [add_assoc,one_add_one_eq_two]
  field_simp
  ring

end
end TreeAudit.SmallHall
