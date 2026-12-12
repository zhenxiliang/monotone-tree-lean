import TreeAudit.Hall

/-! Converting a system of finite matches to a single globally injective
labelling, including the last transition which can use non-unit edges. -/
namespace TreeAudit.Assemble
open Finset Hall Incidence ShadowBridge
noncomputable section

variable {n t : ℕ}
abbrev Family (n : ℕ) := Finset (Cube n)

def Realized (n t : ℕ) (F : Family n) : Prop :=
  ∃ f : Labels n, IsLabelling t f ∧
    (∀ i, i ≤ t → ∀ x, (f i x).card = i) ∧ F = univ.image (f t)

theorem root (n : ℕ) : Realized n 0 {∅} := by
  refine ⟨fun _ _ => ∅,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i hi; omega
  · intro i hi
    have e : i=0 := by omega
    subst i
    exact fun _ _ _ => Subsingleton.elim _ _
  · intro i j h k;omega
  · intro i hi x; simp;omega
  · simp

theorem realized_info {F : Family n} (h : Realized n t F) :
    (∀ A ∈ F, A.card=t) ∧ F.card=2^t := by
  obtain ⟨f,hf,hc,rfl⟩ := h
  constructor
  · intro A hA
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    exact hc t le_rfl x
  · rw [card_image_of_injective _ (hf.inj t le_rfl),card_univ]
    simp [Word,Fintype.card_fun]

def atNext (f : Labels n) (z : Word (t+1) → Cube n) : Labels n :=
  fun i x => if h : i=t+1 then z (h ▸ x) else f i x

theorem old_eq (f : Labels n) (z : Word (t+1) → Cube n) (i : ℕ) (hi : i ≤ t) :
    atNext f z i = f i := by
  funext x
  simp [atNext,show i≠t+1 by omega]

theorem new_eq (f : Labels n) (z : Word (t+1) → Cube n) :
    atNext f z (t+1) = z := by
  funext x; simp [atNext]

theorem extend {f : Labels n} {z : Word (t+1) → Cube n}
    (hf : IsLabelling t f) (hc : ∀ i, i ≤ t → ∀ x, (f i x).card = i)
    (hz : Function.Injective z) (hs : ∀ x, f t (parent x) ⊂ z x) :
    IsLabelling (t+1) (atNext f z) := by
  constructor
  · intro i hi x
    by_cases e : i=t
    · subst i; rw [new_eq,old_eq f z t (le_refl _)]; exact hs x
    · rw [old_eq f z i (by omega),old_eq f z (i+1) (by omega)]
      exact hf.step i (by omega) x
  · intro i hi
    by_cases e : i=t+1
    · subst i; rw [new_eq]; exact hz
    · rw [old_eq f z i (by omega)]
      exact hf.inj i (by omega)
  · intro i j hij hj x y
    rw [old_eq f z i (by omega)]
    by_cases e : j=t+1
    · subst j
      rw [new_eq]
      intro q
      have lb := card_lt_card (hs y)
      rw [hc _ le_rfl,← q,hc i (by omega)] at lb
      omega
    · rw [old_eq f z j (by omega)]
      exact hf.sep i j hij (by omega) x y

/-- The last bit and its parent's label index all the doubled left vertices. -/
def copy {F : Family n} (f : Word t → Cube n)
    (he : F = univ.image f) (x : Word (t+1)) : ↥F × Bool :=
  (⟨f (parent x), he.symm ▸ mem_image_of_mem f (mem_univ _)⟩,x (Fin.last t))

theorem copy_injective {F : Family n} {f : Word t → Cube n}
    (he : F = univ.image f) (hf : Function.Injective f) :
    Function.Injective (copy f he) := by
  intro x y h
  have p : parent x = parent y := hf (congrArg (fun a => a.1.val) h)
  have b : x (Fin.last t) = y (Fin.last t) := congrArg Prod.snd h
  have q : Fin.init (α:=fun _ => Bool) x = Fin.init (α:=fun _ => Bool) y := p
  exact (Fin.snoc_init_self (α:=fun _ => Bool) x).symm.trans
    ((congrArg₂ (fun z a => Fin.snoc (α:=fun _ => Bool) z a) q b).trans
      (Fin.snoc_init_self (α:=fun _ => Bool) y))

theorem copy_surjective {F : Family n} {f : Word t → Cube n}
    (he : F = univ.image f) : Function.Surjective (copy f he) := by
  rintro ⟨⟨A,hA⟩,b⟩
  rw [he] at hA
  obtain ⟨x,_,rfl⟩ := mem_image.mp hA
  refine ⟨Fin.snoc (α:=fun _ => Bool) x b,?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change f (Fin.init (α:=fun _ => Bool) (Fin.snoc (α:=fun _ => Bool) x b)) = _
    rw [Fin.init_snoc]
  · exact Fin.snoc_last (α:=fun _ => Bool) b x

theorem unit_step {F : Family n} (h : Realized n t F)
    (m : ↥F × Bool → Cube n) (hinj : Function.Injective m)
    (ok : ∀ p, m p ∈ upper p.1.val) :
    Realized n (t+1) (univ.image m) := by
  obtain ⟨f,hf,hc,he⟩ := h
  let z := m ∘ copy (f t) he
  have hz : Function.Injective z := hinj.comp (copy_injective he (hf.inj t le_rfl))
  have e (x : Word (t+1)) : f t (parent x) ⊆ z x ∧ (z x).card = t+1 := by
    have h' := mem_upper.mp (ok (copy (f t) he x))
    exact ⟨h'.1,h'.2.trans (congrArg Nat.succ (hc t le_rfl _))⟩
  have hs (x : Word (t+1)) : f t (parent x) ⊂ z x := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨(e x).1,?_⟩
    intro eq
    have q := (e x).2
    rw [← eq,hc t le_rfl] at q
    omega
  refine ⟨atNext f z,extend hf hc hz hs,?_,?_⟩
  · intro i hi x
    by_cases q : i=t+1
    · subst i; rw [new_eq];exact (e x).2
    · rw [old_eq f z _ (by omega)]
      exact hc _ (by omega) _
  · rw [new_eq]
    ext A
    constructor
    · intro ha
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      obtain ⟨x,rfl⟩ := copy_surjective he a
      exact mem_image_of_mem z (mem_univ x)
    · intro ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem m (mem_univ _)

theorem finish {F : Family n} (h : Realized n t F)
    (m : ↥F × Bool → Cube n) (hinj : Function.Injective m)
    (ok : ∀ p, m p ∈ strictUpper p.1.val) :
    Embeds (t+1) n := by
  obtain ⟨f,hf,hc,he⟩ := h
  exact ⟨atNext f (m ∘ copy (f t) he),
    extend hf hc (hinj.comp (copy_injective he (hf.inj t le_rfl)))
      fun x => mem_strictUpper.mp (ok _)⟩

theorem finish_from_budget {F G : Family n} {e : ℕ} {a : ℝ}
    (h : Realized n t F) (gap : 2 ≤ n-t) (ha : 0 < a)
    (loss : (F \ G).card ≤ e) (budget : Budget n t e G a true) :
    Embeds (t+1) n := by
  have hF := realized_info h
  obtain ⟨m,hm,legal⟩ := matching gap hF.1 hF.2.le loss ha budget
  exact finish h m hm legal

end
end TreeAudit.Assemble
