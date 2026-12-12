import TreeAudit.MomentEnd

/-! Keep each terminal term until after the summation over all centers.
This proves (3) with the original prefix labels and the actual tag supports. -/
namespace TreeAudit.Moment
open Finset Route Assemble Incidence
open Refined (Data)
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {a : Data p} {f : Fees p} {b : Tag n}
  {B : Family n} {E C : Cube n} {m D h₀ U R₀ μ J : ℝ}

/-- The contribution at an actual key before bounding the first coefficient
or the raw density. The selected starting kernel is uniform on the prefix. -/
theorem key_charge (sel : a.Selected B h₀) (hR : a.M*a.δ+a.bound ≤ R₀)
    (he : E.card ≤ p.stop) {K : ℝ} (hk : 0 ≤ K) :
    (∑ A ∈ B.filter (fun X => X ⊆ E), a.kernel B E/a.kernel B A*K) ≤
        R₀ * K * (rawW B a.M E*a.kernel B E) := by
  have eq (A) (ha : A ∈ B.filter (fun X => X ⊆ E)) :
      a.kernel B E/a.kernel B A*K = a.kernel B E/h₀*K := by
    rw [show a.kernel B A=h₀ from sel.uniform A (mem_filter.mp ha).1]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((PrefixBridge.R0_bound sel a.hm).trans hR) hk)
      (mul_nonneg (rawW_nonneg B a.hm E) (a.pos B E he).le)
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) h
  rw [rawW]
  have pos := a.hm
  have hh := sel.positive
  field_simp
  ring

theorem by_keys (f : Fees p) (hb : b ∈ targets p) (sel : a.Selected B h₀)
    (ht : p.start < b.due) (hR : a.M*a.δ + a.bound ≤ R₀)
    (mesh : Tau.Mesh a b.due b.length)
    (high : ∀ A, A ∈ b.ends A → amplitude f (a.kernel B) b A ≤ mesh.u (mesh.pick B (b.roof A))) :
    (keyCount n b.due b.length:ℝ) * (∑ A ∈ B, first f (a.kernel B) b A) ≤
      ∑ E ∈ b.keys, (initialRate p R₀ 1 b.due b.length * (mesh.selected B E).first) *
        (rawW B a.M E * a.kernel B E) := by
  let c := control mesh hb sel high
  let K := fun E => (mesh.selected B E).first
  have kn (E) (_he : E ∈ b.keys) : 0 ≤ K E := Tau.Strip.first_nn _
  have ha := (realized_info sel.realized).1
  have estimate := sum_le_sum (s:=B) (fun A h =>
    (c.start_bound hb (a.valid B) (a.pos B) ht (ha A h) ⟨A,h,Subset.rfl⟩).trans
      (c.sum_keys hb (ha A h) (a.pos B) K kn
        (fun X _ => (mesh.selected B (b.roof X)).start hb sel h)))
  rw [sum_comm] at estimate
  refine (mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro E he
  rw [←sum_filter,←mul_sum]
  have hit := key_charge sel hR ((Tag.key_size hb he).trans_le (Tag.height_le hb)) (kn E he)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hit
    (mul_nonneg (Nat.cast_nonneg _) (scale_nn _ _ _))) (Nat.cast_nonneg _)).trans ?_
  unfold K initialRate
  exact le_of_eq (by ring)

namespace Final
variable (g : Final a (f.moment p.stop 0) R₀ m D μ J)

/-- All terminal keys are Johnson neighbors. -/
theorem hall_subset (hc : C ∈ level n p.stop) :
    (Tag.hall C).keys ⊆ near (level n p.stop) C := by
  have hb := (mem_filter.mp (hall_today p.ord le_rfl p.terminal hc)).1
  intro E he
  rw [Tag.keys,if_neg (by simp [Tag.grouped])] at he
  have h : E.card = C.card := (Tag.mem_ends.mp he).1
  exact mem_filter.mpr ⟨mem_level.mpr (h.trans (mem_level.mp hc)),Tag.outside_one hb trivial he⟩

def centerRate (a : Data p) (f : Fees p) (B : Family n) (C : Cube n) :=
  ∑ A ∈ B, first f (a.kernel B) (.hall C) A

theorem cost (sel : a.Selected B h₀) (ht : p.start < p.stop)
    (hR : a.M*a.δ + a.bound ≤ R₀) (hc : C ∈ level n p.stop) :
    ((n-p.stop:ℕ):ℝ)*p.stop*centerRate a f B C ≤
      ∑ E ∈ near (level n p.stop) C, g.exponent B E := by
  obtain ⟨hb,due⟩ := mem_filter.mp (hall_today p.ord le_rfl p.terminal hc)
  have eq : (Tag.hall C).length = 0 := rfl
  have hi : p.start < (Tag.hall C).due := ht.trans_eq due.symm
  have est := by_keys f hb sel hi hR
  rw [due,eq] at est
  have start (A) (_ha : A ∈ (Tag.hall C).ends A) :
      amplitude f (a.kernel B) (.hall C) A ≤ g.mesh.u (g.mesh.pick B ((Tag.hall C).roof A)) := by
    rw [amplitude,if_neg (by simp [Tag.grouped]),Fees.U,due,eq]
    exact g.start _
  have bound := est g.mesh start
  rw [keyCount,if_pos rfl,Nat.cast_mul] at bound
  apply bound.trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hall_subset hc)
    (fun E he _ => g.exponent_nn hR (B:=B) (mem_filter.mp he).1))
  apply sum_le_sum
  intro E he
  have h := (mem_level.mp (mem_filter.mp (hall_subset hc he)).1).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.mass (g.first_nn B E))
    (mul_nonneg (rawW_nonneg B a.hm E) (a.pos B E h).le)

include g in
theorem aggregate (sel : a.Selected B h₀) (ht : p.start < p.stop)
    (hR : a.M*a.δ + a.bound ≤ R₀) (miss : MeanMiss B p.stop m) :
    (∑ C ∈ level n p.stop, Real.exp (centerRate a f B C)) ≤
      (n.choose p.stop:ℝ) * (1+μ*J) :=
  terminal sel p.ord ((Nat.zero_le _).trans_lt ht) (Data.stop_lt p) a.hm
    (g.exponent B) (centerRate a f B) (fun _ he => g.exponent_nn hR he)
    (fun _ hc => g.cost sel ht hR hc) g.pos g.smooth g.nn g.mean
    (fun _ he => g.edge hR sel miss he)

end Final
end
end TreeAudit.Moment
