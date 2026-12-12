import TreeAudit.Tree

/-! Project the subtree below a fixed child by removing one common coordinate.
The root can be nonempty and its outgoing edges may add multiple coordinates. -/
namespace TreeAudit.Subtree
open Finset
variable {d n i : ℕ}

def left (x : Word i) : Word (i+1) := Fin.cons false x

theorem left_inj : Function.Injective (@left i) := by
  intro x y h
  funext k
  simpa [left] using congrFun h k.succ

theorem parent_left (x : Word (i+1)) : parent (left x) = left (parent x) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [parent,left]
  · change left x j.castSucc.succ = left (parent x) j.succ
    simp [left,parent]

def project (a : Fin (n+1)) (S : Cube (n+1)) : Cube n :=
  univ.filter fun k => a.succAbove k ∈ S

theorem subset_iff (a : Fin (n+1)) {S T : Cube (n+1)} (ht : a ∈ T) :
    project a S ⊆ project a T ↔ S ⊆ T := by
  constructor
  · intro h x hx
    by_cases eq : x=a
    · exact eq.symm ▸ ht
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ k,hx⟩))).2
  · intro h k hk
    exact mem_filter.mpr ⟨mem_univ k,h (mem_filter.mp hk).2⟩

theorem recover {a : Fin (n+1)} {S T : Cube (n+1)} (hs : a ∈ S) (ht : a ∈ T)
    (eq : project a S = project a T) : S=T :=
  Finset.Subset.antisymm ((subset_iff a ht).mp (by rw [eq])) ((subset_iff a hs).mp (by rw [eq]))

theorem prune (h : Embeds (d+1) (n+1)) : Embeds d n := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨a,ha,_⟩ := exists_of_ssubset (hf.step 0 (by omega) (left (fun _ => false)))
  have mem (k : ℕ) (hk : k ≤ d) (x : Word k) : a ∈ f (k+1) (left x) := by
    induction k with
    | zero =>
      have e : x = fun _ => false := funext (fun j => Fin.elim0 j)
      exact e.symm ▸ ha
    | succ k ih =>
      apply (hf.step (k+1) (by omega) (left x)).1
      rw [parent_left]
      exact ih (by omega) _
  refine ⟨fun k x => project a (f (k+1) (left x)), ?_, ?_, ?_⟩
  · intro k hk x
    have hs := hf.step (k+1) (by omega) (left x)
    rw [parent_left] at hs
    exact ⟨(subset_iff a (mem _ hk x)).mpr hs.1,
      fun rev => hs.2 ((subset_iff a (mem _ hk.le _)).mp rev)⟩
  · intro k hk x y eq
    exact left_inj (hf.inj (k+1) (by omega) (recover (mem _ hk x) (mem _ hk y) eq))
  · intro k l kl hl x y eq
    exact hf.sep (k+1) (l+1) (by omega) (by omega) _ _
      (recover (mem _ (kl.le.trans hl) x) (mem _ hl y) eq)

theorem growth (d : ℕ) : dimension d + 1 ≤ dimension (d+1) := by
  have hd := (leaf_bound (dimension_spec (d+1))).1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show dimension (d+1) ≠ 0 by omega)
  have h := dimension_spec (d+1)
  rw [hk] at h ⊢
  exact Nat.succ_le_succ (dimension_le (prune h))

theorem transfer (d : ℕ) (inc : threshold (d+1) ≤ threshold d + 1)
    (upper : dimension (d+1) ≤ threshold (d+1)+1) :
    dimension d ≤ threshold d + 1 := by
  have := growth d
  omega

end TreeAudit.Subtree
