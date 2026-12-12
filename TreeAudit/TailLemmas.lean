import TreeAudit.Substitution

/-! A single extension table can also be used on its own. Only a singleton
first layer is needed to deploy an indexed two-to-one extension. -/
namespace TreeAudit.TailLemmas

open Finset Tables Substitution Layouts Device

variable {s a n r h : ℕ}

theorem singleton_pair {f : Labels s} (hf : IsLabelling (1+h) f)
    (hw : ∀ x, (f 1 x).card = 1) : HasPairs s 1 h := by
  have hchoice (x : Word 1) : ∃ z, f 1 x = {z} := card_eq_one.mp (hw x)
  obtain ⟨choose,hchoose⟩ := Classical.axiomOfChoice hchoice
  let coord : Fin 1 × Bool → Fin s := fun b => choose (fun _ => b.2)
  refine ⟨f,coord,hf,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hx : f 1 (fun _ => b) = f 1 (fun _ => c) := by
      rw [hchoose,hchoose]
      exact congrArg (fun z => ({z} : Cube s)) he
    have bt : b=c := congrFun (hf.inj 1 (by omega) hx) 0
    exact Prod.ext (Subsingleton.elim i j) bt
  · intro u
    rw [hchoose]
    ext z
    rw [mem_singleton,mem_image]
    have eq (i : Fin 1) : coord (i,u i) = choose u := by
      exact congrArg choose (funext fun j => congrArg u (Subsingleton.elim i j))
    constructor
    · rintro rfl
      exact ⟨0,mem_univ _,eq _⟩
    · rintro ⟨i,_,h⟩
      exact h.symm.trans (eq _)

/-- A template with two initial pairs automatically has a singleton first
layer, because its children at the second level have weight at most two. -/
theorem from_two (P : HasPairs s 2 h) : HasPairs s 1 (h+1) := by
  obtain ⟨f,coord,hf,_,start⟩ := P
  have hw (x : Word 1) : (f 1 x).card = 1 := by
    have lo := TreeAudit.weight hf 1 (by omega) x
    let y : Word 2 := Fin.snoc (α:=fun _ => Bool) x false
    have par : parent y = x := Fin.init_snoc (α:=fun _ => Bool) false x
    have upper := card_lt_card (hf.step 1 (by omega) y)
    rw [par,start] at upper
    have he : (univ.image (fun i => coord (i,y i))).card ≤ 2 := by
      exact card_image_le.trans (by simp)
    omega
  have hh : IsLabelling (1+(h+1)) f := by
    rw [show 1+(h+1) = 2+h by omega]
    exact hf
  exact singleton_pair hh hw

theorem from_unit (T : UnitTree (1+h) n) : HasPairs n 1 h :=
  singleton_pair T.valid (T.unit 1 (by omega))

theorem injective_step (T : Table a n) (hc : T.Cap 1) (E : Embeds h (1+r)) :
    Embeds (a+h) (n+r) := by
  obtain ⟨P⟩ := (no_pairs E).template (q:=1) (r:=r) rfl
  exact P.substitute (single T hc)

theorem pair_step (T : Table a n) (hc : T.Cap 2) (E : HasPairs (2+r) 1 h) :
    Embeds (a+h) (n+r) := by
  obtain ⟨P⟩ := E.template (q:=0) (r:=r) rfl
  exact P.substitute (paired T (T.number hc))

end TreeAudit.TailLemmas
