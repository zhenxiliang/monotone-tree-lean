import TreeAudit.Target

namespace TreeAudit.Route
open Finset Assemble Incidence Chain
noncomputable section
open scoped Classical

/-- An automatic layer is encoded by last = 0. -/
structure Plan (n : ℕ) where
  start : ℕ
  stop : ℕ
  rule : ℕ → Rule
  beta : ℕ → ℕ
  lost : ℕ → ℕ
  repair : ℕ → Bool
  ord : start ≤ stop
  space : 2 ≤ n-stop
  counts : ∀ t, start ≤ t → t < stop → 0 < beta t ∧
    2*(lost t+beta t-1) ≤ lost (t+1)
  plain : ∀ t, start ≤ t → t < stop → repair t = false → lost t = 0 ∧ beta t = 1
  terminal : repair stop = true
  modes : ∀ t, start ≤ t → t < stop →
    ((rule t).slack = 0 ∧ 2*((t:ℝ)+1) ≤ (rule t).room) ∨
    (rule t).slack < ((rule t).last:ℝ)

variable {n t : ℕ} {s : Rule} {H : Cube n → ℝ}
  {F G : Family n}

def localTags (n t l : ℕ) : Finset (Tag n) :=
  if l=0 then (level n t).image Tag.hall
  else if l=1 then (level n (t+1)).image Tag.single
  else (level n t).biUnion fun C => ((upper C).powersetCard l).image (Tag.group C)

def lengths (p : Plan n) (t : ℕ) : Finset ℕ :=
  (if p.repair t then {0} else ∅) ∪
    (if t < p.stop then Icc (⌊(p.rule t).slack⌋₊+1) (p.rule t).last else ∅)

def targets (p : Plan n) : Finset (Tag n) :=
  (Icc p.start p.stop).biUnion fun t =>
    (lengths p t).biUnion fun l => localTags n t l

def today (p : Plan n) (t : ℕ) :=
  (targets p).filter (fun b => b.due=t)

theorem cardinal_tags (n t l : ℕ) :
    (localTags n t l).card ≤
      (if l=0 then n.choose t else if l=1 then n.choose (t+1)
       else n.choose t * (n-t).choose l) := by
  rw [localTags]
  split
  · exact card_image_le.trans (card_level _ _).le
  split
  · exact card_image_le.trans (card_level _ _).le
  rw [← card_level n t]
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro C hC
  refine card_image_le.trans ?_
  rw [card_powersetCard,card_upper,mem_level.mp hC]

theorem valid_tag {p : Plan n} {b : Tag n} (h : b ∈ targets p) :
    b.Allowed p.rule p.repair p.start p.stop := by
  obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  obtain ⟨l,hl,hb⟩ := mem_biUnion.mp hb
  rw [lengths] at hl
  rcases mem_union.mp hl with h₁|h₂
  · split at h₁
    · rename_i he
      have eq := mem_singleton.mp h₁
      subst l
      simp only [localTags,if_true] at hb
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
      simpa only [Tag.Allowed,Tag.due,mem_level.mp hC] using
        (show p.start ≤ i ∧ i ≤ p.stop ∧ p.repair i = true from ⟨lo,up,he⟩)
    · simp at h₁
  split at h₂
  · rename_i hstop
    obtain ⟨hk,hn⟩ := mem_Icc.mp h₂
    have hs := (Nat.floor_lt (p.rule i).slack_nn).mp hk
    rw [localTags,if_neg (show l≠0 by omega)] at hb
    split at hb
    · rename_i he
      subst l
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hb
      simp only [Tag.Allowed,Tag.due,mem_level.mp hS,Nat.add_sub_cancel,Nat.cast_one] at *
      exact ⟨lo,up,by omega,hstop,hs,hn⟩
    · obtain ⟨C,hC,hb⟩ := mem_biUnion.mp hb
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hb
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
      simp only [Tag.Allowed,Tag.due,mem_level.mp hC,sz]
      exact ⟨lo,up,hstop,by omega,hs,hn,sub⟩
  · simp at h₂

theorem today_of {p : Plan n} {l : ℕ} {b : Tag n}
    (lo : p.start ≤ t) (hi : t ≤ p.stop)
    (hl : l ∈ lengths p t) (hb : b ∈ localTags n t l) (due : b.due=t) :
    b ∈ today p t :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨lo,hi⟩,
    mem_biUnion.mpr ⟨l,hl,hb⟩⟩,due⟩

theorem hall_today {p : Plan n} (lo : p.start ≤ t) (hi : t ≤ p.stop)
    (rep : p.repair t = true) {C : Cube n} (hC : C ∈ level n t) :
    Tag.hall C ∈ today p t := by
  refine today_of (l:=0) lo hi ?_ ?_ (mem_level.mp hC)
  · simp [lengths,rep]
  · simpa [localTags] using mem_image_of_mem (Tag.hall (n:=n)) hC

namespace Kernel
variable (K : Kernel s H t) (layer : ∀ A ∈ G, A.card=t)
include K layer

theorem automatic (h : s.slack=0) (hs : 2*((t:ℝ)+1) ≤ s.room)
    {A : Cube n} (ha : A.card=t) : rowTotal s H (n-t) G A = 2 := by
  have le (S : Cube n) (hS : S ∈ upper A) : load H G S ≤ s.limit (n-t) := by
    have hs' := (mem_upper.mp hS).2
    rw [Rule.limit,Rule.amp_zero h,mul_one]
    apply (K.load_single layer S).trans
    apply (mul_le_mul_of_nonneg_right (Tag.count_single G H S)
      (s.ceiling_pos (Nat.sub_pos_of_lt K.lt)).le).trans
    rw [Rule.ceiling,hs',ha,Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_div_iff₀
      s.room_pos (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (n-t))]
  have eq (S : Cube n) (hS : S ∈ upper A) :
      clipped s H (n-t) G A S = 2*prob H (n-t) A S := by
    rw [clipped,Clipping.factor_eq_loss (s.limit_pos (Nat.sub_pos_of_lt K.lt))
      (K.load_nn layer _),Clipping.loss,if_neg (not_lt.mpr (le S hS)),
      raw,Rule.amp_zero h,sub_zero,mul_one,mul_one]
  rw [rowTotal,sum_congr rfl eq,← mul_sum,K.normalized A ha,mul_one]

end Kernel
theorem short_detected (p : Plan n) (lo : p.start ≤ t) (hi : t < p.stop)
    (K : Kernel (p.rule t) H t) (layer : ∀ A ∈ G, A.card=t)
    (A : Cube n) (hA : A ∈ G)
    (short : rowTotal (p.rule t) H (n-t) G A < 2) :
    ∃ b ∈ today p t, b.handles A ∧ b.detects (p.rule t) (n-t) H G := by
  rcases p.modes t lo hi with hp|hs
  · exact False.elim ((not_lt.mpr (K.automatic layer hp.1 hp.2 (layer _ hA)).ge) short)
  obtain ⟨T,sub,hl,hh,avg⟩ := K.short layer (layer _ hA) short hs
  have len : T.card ∈ lengths p t := mem_union_right _ (by rw [if_pos hi]; exact mem_Icc.mpr ⟨hl,hh⟩)
  by_cases he : T.card=1
  · have hsl := (Nat.floor_lt (p.rule t).slack_nn).mp hl
    rw [he,Nat.cast_one] at hsl
    obtain ⟨S,rfl⟩ := card_eq_one.mp he
    have hS := sub (mem_singleton_self _)
    have sz := (mem_upper.mp hS).2.trans (congrArg Nat.succ (layer _ hA))
    simp only [card_singleton,sum_singleton,Nat.cast_one,div_one] at avg len
    refine ⟨Tag.single S,today_of lo hi.le len ?_ ?_,hS,K.hot_single layer S hsl avg⟩
    · rw [localTags,if_neg (by decide : (1:ℕ)≠0),if_pos rfl]
      exact mem_image_of_mem _ (mem_level.mpr sz)
    · simp [Tag.due,sz]
  · refine ⟨Tag.group A T,today_of lo hi.le len ?_ (layer _ hA),rfl,
      K.hot_group layer avg (by omega)⟩
    rw [localTags,if_neg (by omega : T.card ≠ 0),if_neg he]
    exact mem_biUnion.mpr ⟨A,mem_level.mpr (layer _ hA),
      mem_image_of_mem _ (mem_powersetCard.mpr ⟨sub,rfl⟩)⟩

theorem short_cover (p : Plan n) (lo : p.start ≤ t) (hi : t < p.stop)
    (K : Kernel (p.rule t) H t) (layer : ∀ A ∈ G, A.card=t)
    (F : Family n) :
    marked F G \ retained (p.rule t) H t F G ⊆
      (today p t).biUnion (fun b => b.owners (p.rule t) (n-t) H F G) := by
  intro a ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  have hg : a.val ∈ G := (mem_filter.mp ha).2
  have short : rowTotal (p.rule t) H (n-t) G a.val < 2 := by
    by_contra! h
    exact hn (mem_filter.mpr ⟨ha,h⟩)
  obtain ⟨b,hb,hown,hot⟩ := short_detected p lo hi K layer _ hg short
  exact mem_biUnion.mpr ⟨b,hb,by rw [Tag.owners,if_pos hot]; exact mem_filter.mpr ⟨mem_univ _,hown⟩⟩
end
end TreeAudit.Route
