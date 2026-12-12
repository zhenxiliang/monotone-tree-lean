import TreeAudit.GridParts

/-! Evaluate suffix products by extending the previously computed shorter
suffix. The integer values agree exactly with the original verifier. -/
namespace TreeAudit.Reverse
open Finset hiding val
open GridCalc PlanFixed Refined PsiFixed
variable {i t n : ℕ}

def suffix (f : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | v+1 => f (t-(v+1)) * suffix f t v

def diagonal (g : ℕ) : ℕ → ℕ
  | 0 => 1
  | v+1 => (g+v+1)*diagonal g v / (v+1)

theorem diagonal_eq (g v : ℕ) : diagonal g v = (g+v).choose v := by
  induction v with
  | zero => rw [diagonal,Nat.choose_zero_right]
  | succ v ih =>
    rw [diagonal,ih, Nat.add_succ]
    exact Nat.div_eq_of_eq_mul_left (by omega) (Nat.succ_mul_choose_eq (g+v) v)

theorem suffix_eq (f : ℕ → ℕ) (t i : ℕ) :
    suffix f t (t-i) = SpectralFixed.product (fun k => f (i+k)) (t-i) := by
  rw [SpectralFixed.product_eq,← prod_Ico_eq_prod_range]
  rcases le_or_gt i t with h|h
  · induction h using Nat.decreasingInduction with
    | self => simp [suffix]
    | of_succ i hi ih =>
      rw [show t-i=t-(i+1)+1 by omega,suffix,show t-(t-(i+1)+1)=i by omega,
        ih,prod_eq_prod_Ico_succ_bot hi]
  · simp [Ico_eq_empty_of_le h.le,Nat.sub_eq_zero_of_le h.le,suffix]

variable (p : Program)
def mult (t i : ℕ) :=
  up (p.Q*((t-i+1)*suffix p.ampN t (t-i)))
    (suffix p.ampD t (t-i) * diagonal (p.n-t) (t-i))

def direct (t i : ℕ) :=
  up (p.Q * suffix (fun k => (p.n-k)*p.roomD) t (t-i))
    (suffix p.roomN t (t-i))

theorem mult_eq (ht : t ≤ p.n) (i : ℕ) : mult p t i = p.mult i t := by
  rw [mult,Program.mult,Program.scaleN,Program.scaleD,suffix_eq,suffix_eq,
    diagonal_eq,HallFixed.bin_eq]
  rcases le_total i t with h|h
  · rw [show p.n-t+(t-i)=p.n-i by omega]
  · rw [Nat.sub_eq_zero_of_le h,Nat.choose_zero_right,Nat.choose_zero_right]

theorem direct_eq (t i : ℕ) : direct p t i = p.direct i t := by
  rw [direct,Program.direct,Program.directN,Program.directD,suffix_eq,suffix_eq]

def fast (e : ExternalInit p) (t l : ℕ) : Inputs :=
  { args p e t l with mult := mult p t, direct := direct p (rank t l) }

theorem fast_eq (e : ExternalInit p) (l : ℕ) (ht : t ≤ p.n) :
    fast p e t l = args p e t l := by
  have m : mult p t = fun i => p.mult i t := funext (mult_eq p ht)
  have d : direct p (rank t l) = fun i => p.direct i (rank t l) :=
    funext (direct_eq p _)
  rw [fast,m,d]
  rfl
end TreeAudit.Reverse
