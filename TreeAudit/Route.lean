import TreeAudit.Reduction
import TreeAudit.Swap
import TreeAudit.Clipping

/-! Fractional assignment on the actual Boolean lattice. Rows are restricted
to a family; the sums over possible children extend by zero off the upper
shadow. Clipping never increases a row entry. -/
namespace TreeAudit.Route
open Finset Assemble Incidence Chain
noncomputable section
open scoped Classical

variable {n t : ℕ}

structure Rule where
  room : ℝ
  slack : ℝ
  last : ℕ
  slack_nn : 0 ≤ slack
  slack_lt : slack < room

namespace Rule

def amp (s : Rule) := s.room / (s.room-s.slack)
def ceiling (s : Rule) (g : ℕ) := (g:ℝ) / s.room
def limit (s : Rule) (g : ℕ) := (g:ℝ) / (2*s.amp)
def demand (s : Rule) (g k : ℕ) :=
  Clipping.threshold (s.limit g) s.slack k s.last ⌈s.room⌉₊

theorem room_pos (s : Rule) : 0 < s.room := s.slack_nn.trans_lt s.slack_lt
theorem amp_pos (s : Rule) : 0 < s.amp := div_pos s.room_pos (sub_pos.mpr s.slack_lt)
theorem ceiling_pos (s : Rule) {g : ℕ} (hg : 0 < g) : 0 < s.ceiling g :=
  div_pos (Nat.cast_pos.mpr hg) s.room_pos
theorem limit_pos (s : Rule) {g : ℕ} (hg : 0 < g) : 0 < s.limit g :=
  div_pos (Nat.cast_pos.mpr hg) (mul_pos (by norm_num) s.amp_pos)
theorem amp_zero {s : Rule} (hr : s.slack=0) : s.amp=1 := by
  rw [amp,hr,sub_zero,div_self s.room_pos.ne']
end Rule

def weight (H : Cube n → ℝ) (A S : Cube n) :=
  if S ∈ upper A then H S / H A else 0

def prob (H : Cube n → ℝ) (g : ℕ) (A S : Cube n) :=
  weight H A S / (g:ℝ)

structure Kernel (s : Rule) (H : Cube n → ℝ) (t : ℕ) : Prop where
  lt : t < n
  normalized : ∀ A : Cube n, A.card = t → ∑ S ∈ upper A, prob H (n-t) A S = 1
  bounded : ∀ A : Cube n, A.card = t → ∀ S,
    0 ≤ weight H A S ∧ weight H A S ≤ s.ceiling (n-t)

theorem upper_inj (A : Cube n) : Set.InjOn (fun y => insert y A) (↑(Aᶜ) : Set (Fin n)) := by
  intro x hx y _ e
  change insert x A = insert y A at e
  have m : x ∈ insert y A := e ▸ mem_insert_self _ _
  exact (mem_insert.mp m).resolve_right (mem_compl.mp hx)

theorem normalized_of_sum (H : Cube n → ℝ) (A : Cube n)
    (h : ∑ y ∈ Aᶜ, H (insert y A) / (((n-A.card:ℕ):ℝ)*H A) = 1) :
    ∑ S ∈ upper A, prob H (n-A.card) A S = 1 := by
  unfold upper
  rw [sum_image (upper_inj A)]
  refine Eq.trans (sum_congr rfl ?_) h
  intro y hy
  have hs : insert y A ∈ upper A := mem_image_of_mem _ hy
  rw [prob,weight,if_pos hs,div_div, mul_comm]
  
theorem kernel_of_smooth {s : Rule} {h : ℕ} (ht : t < h) (hn : h < n)
    (B : Family n) (L : ℕ) {δ M : ℝ} (hd : 0 < δ) (hm : 0 < M)
    (room : s.room = ((n-t:ℕ):ℝ) - (L:ℝ)*((n-h:ℕ):ℝ)/(((n-h:ℕ):ℝ)+L)) :
    Kernel s (fun A => Swap.cond h A (Swap.smoothed B L δ M)) t := by
  have pos := Swap.smooth_pos B L hd hm
  refine ⟨ht.trans hn, ?_, ?_⟩
  · intro A hA
    rw [← hA]
    exact normalized_of_sum _ A (Swap.row_sum pos (hA ▸ ht) hn)
  · intro A hA S
    rw [weight]
    split
    · rename_i hS
      have hs := (mem_upper.mp hS).2
      have p : 0 < Swap.cond h A (Swap.smoothed B L δ M) := Swap.cond_pos pos (by omega) hn.le
      have q : 0 < Swap.cond h S (Swap.smoothed B L δ M) := Swap.cond_pos pos (by omega) hn.le
      refine ⟨(div_pos q p).le,?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
      rw [Rule.ceiling,room,← hA]
      exact Swap.smooth_transition B L hd hm (by omega) hn (mem_compl.mp hx)
    · exact ⟨le_rfl,(s.ceiling_pos (Nat.sub_pos_of_lt (ht.trans hn))).le⟩

def load (H : Cube n → ℝ) (G : Family n) (S : Cube n) :=
  ∑ A ∈ G, weight H A S

def raw (s : Rule) (H : Cube n → ℝ) (g : ℕ) (A S : Cube n) :=
  2*s.amp*prob H g A S

def clipped (s : Rule) (H : Cube n → ℝ) (g : ℕ) (G : Family n) (A S : Cube n) :=
  raw s H g A S * Clipping.factor (s.limit g) (load H G S)

def rowTotal (s : Rule) (H : Cube n → ℝ) (g : ℕ) (G : Family n) (A : Cube n) :=
  ∑ S ∈ upper A, clipped s H g G A S

namespace Kernel
variable {s : Rule} {H : Cube n → ℝ} {G : Family n}
variable (K : Kernel s H t) (layer : ∀ A ∈ G, A.card=t)
include K

theorem prob_bounds {A : Cube n} (hA : A.card=t) (S : Cube n) :
    0 ≤ prob H (n-t) A S ∧ prob H (n-t) A S ≤ 1/s.room := by
  have hp : 0 < ((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt K.lt)
  obtain ⟨lo,hi⟩ := K.bounded A hA S
  refine ⟨div_nonneg lo hp.le, (div_le_iff₀ hp).mpr ?_⟩
  rw [one_div,mul_comm,← div_eq_mul_inv]; exact hi

include layer
theorem load_nn (S : Cube n) : 0 ≤ load H G S :=
  sum_nonneg (fun A hA => (K.bounded A (layer A hA) S).1)

theorem factor_bounds (S : Cube n) :
    0 ≤ Clipping.factor (s.limit (n-t)) (load H G S) ∧
    Clipping.factor (s.limit (n-t)) (load H G S) ≤ 1 := by
  rw [Clipping.factor]
  split
  · simp
  · exact ⟨le_min zero_le_one (div_nonneg (s.limit_pos (Nat.sub_pos_of_lt K.lt)).le
      (K.load_nn layer S)),min_le_left _ _⟩

theorem clip_bounds {A : Cube n} (hA : A.card=t) (S : Cube n) :
    0 ≤ clipped s H (n-t) G A S ∧ clipped s H (n-t) G A S ≤ raw s H (n-t) A S := by
  have p := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.amp_pos.le)
    (K.prob_bounds hA S).1
  exact ⟨mul_nonneg p (K.factor_bounds layer S).1,
    mul_le_of_le_one_right p (K.factor_bounds layer S).2⟩

theorem clip_col (S : Cube n) :
    (∑ A ∈ G, clipped s H (n-t) G A S) ≤ 1 := by
  have hg : 0 < ((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt K.lt)
  have hpos : 0 < (2:ℝ)*s.amp := mul_pos (by norm_num) s.amp_pos
  have fac : load H G S * Clipping.factor (s.limit (n-t)) (load H G S) ≤ s.limit (n-t) := by
    rw [Clipping.factor]
    split
    · rename_i e
      rw [e,zero_mul]
      exact (s.limit_pos (Nat.sub_pos_of_lt K.lt)).le
    · rename_i h
      have h0 := lt_of_le_of_ne (K.load_nn layer S) (Ne.symm h)
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) h0.le).trans
        (mul_div_cancel₀ _ h0.ne').le
  simp only [clipped,raw,prob,div_eq_mul_inv,← sum_mul,← mul_sum]
  change 2*s.amp*(load H G S * (((n-t:ℕ):ℝ)⁻¹))*_ ≤ _
  rw [Rule.limit] at fac
  rw [← div_eq_mul_inv,← mul_div_assoc,div_mul_eq_mul_div, div_le_iff₀ hg, one_mul, mul_assoc]
  exact (le_div_iff₀' hpos).mp fac

end Kernel
end
end TreeAudit.Route
