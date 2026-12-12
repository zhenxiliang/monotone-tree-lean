import TreeAudit.T16
import TreeAudit.RootPair

/-!
Unconditional additional embeddings from the kernel-checked 16/22 table.
Its two-to-one extension consumes one initial level and two coordinates of
any positive-depth template. Its output can be used again as the template.
-/
namespace TreeAudit.T16Range
open TreeAudit.Small TreeAudit.DList

theorem shift {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (E : Embeds d m) :
    Embeds (d+15) (m+20) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1+k+15 = 16+k by omega,show 2+l+20 = 22+l by omega]
  exact RootPair.compress T16.table T16.cap E

theorem shift15 (d : ℕ) (hd : 1 ≤ d) :
    dimension (d+15) ≤ dimension d + 20 := by
  have hm : 2 ≤ dimension d := by
    by_cases h : d=1
    · rw [h,D1]
    · exact le_trans (show 2 ≤ d by omega) (leaf_bound (dimension_spec d)).1
  exact dimension_le (shift hd hm (dimension_spec d))

theorem e14 : Embeds 14 20 := Join.embeds_add tree1 tree13
theorem e15 : Embeds 15 21 := Join.embeds_add tree2 tree13
theorem e16 : Embeds 16 22 := shift (by decide) (by decide) tree1
theorem e17 : Embeds 17 23 := shift (by decide) (by decide) tree2
theorem e18 : Embeds 18 25 := shift (by decide) (by decide) tree3
theorem e19 : Embeds 19 26 := shift (by decide) (by decide) tree4
theorem e20 : Embeds 20 28 := shift (by decide) (by decide) tree5
theorem e21 : Embeds 21 29 := shift (by decide) (by decide) tree6
theorem e22 : Embeds 22 30 := shift (by decide) (by decide) tree7
theorem e23 : Embeds 23 32 := shift (by decide) (by decide) tree8
theorem e24 : Embeds 24 33 := shift (by decide) (by decide) tree9
theorem e25 : Embeds 25 34 := shift (by decide) (by decide) tree10
theorem e26 : Embeds 26 36 := shift (by decide) (by decide) tree11
theorem e27 : Embeds 27 37 := shift (by decide) (by decide) tree12
theorem e28 : Embeds 28 38 := shift (by decide) (by decide) tree13
theorem e29 : Embeds 29 40 := shift (by decide) (by decide) e14
theorem e30 : Embeds 30 41 := shift (by decide) (by decide) e15
theorem e31 : Embeds 31 42 := shift (by decide) (by decide) e16
theorem e32 : Embeds 32 43 := shift (by decide) (by decide) e17
theorem e33 : Embeds 33 45 := shift (by decide) (by decide) e18
theorem e34 : Embeds 34 46 := shift (by decide) (by decide) e19
theorem e35 : Embeds 35 48 := shift (by decide) (by decide) e20
theorem e36 : Embeds 36 49 := shift (by decide) (by decide) e21
theorem e37 : Embeds 37 50 := shift (by decide) (by decide) e22
theorem e38 : Embeds 38 52 := shift (by decide) (by decide) e23
theorem e39 : Embeds 39 53 := shift (by decide) (by decide) e24
theorem e40 : Embeds 40 54 := shift (by decide) (by decide) e25
theorem e41 : Embeds 41 56 := shift (by decide) (by decide) e26
theorem e42 : Embeds 42 57 := shift (by decide) (by decide) e27
theorem e43 : Embeds 43 58 := shift (by decide) (by decide) e28
theorem e44 : Embeds 44 60 := shift (by decide) (by decide) e29
theorem e45 : Embeds 45 61 := shift (by decide) (by decide) e30
theorem e46 : Embeds 46 62 := shift (by decide) (by decide) e31
theorem e47 : Embeds 47 63 := shift (by decide) (by decide) e32
theorem e48 : Embeds 48 65 := shift (by decide) (by decide) e33
theorem e49 : Embeds 49 66 := shift (by decide) (by decide) e34
theorem e51 : Embeds 51 69 := shift (by decide) (by decide) e36
theorem e52 : Embeds 52 70 := shift (by decide) (by decide) e37
theorem e54 : Embeds 54 73 := shift (by decide) (by decide) e39
theorem e55 : Embeds 55 74 := shift (by decide) (by decide) e40
theorem e57 : Embeds 57 77 := shift (by decide) (by decide) e42
theorem e58 : Embeds 58 78 := shift (by decide) (by decide) e43
theorem e61 : Embeds 61 82 := shift (by decide) (by decide) e46
theorem e62 : Embeds 62 83 := shift (by decide) (by decide) e47
theorem e64 : Embeds 64 86 := shift (by decide) (by decide) e49
theorem e67 : Embeds 67 90 := shift (by decide) (by decide) e52
theorem e77 : Embeds 77 103 := shift (by decide) (by decide) e62

theorem exact16 : dimension 16 = 22 :=
  Nat.le_antisymm (dimension_le e16) (N16 ▸ lower_bound 16)
theorem exact17 : dimension 17 = 23 :=
  Nat.le_antisymm (dimension_le e17) (N17 ▸ lower_bound 17)
theorem exact18 : dimension 18 = 25 :=
  Nat.le_antisymm (dimension_le e18) (N18 ▸ lower_bound 18)
theorem exact19 : dimension 19 = 26 :=
  Nat.le_antisymm (dimension_le e19) (N19 ▸ lower_bound 19)
theorem exact21 : dimension 21 = 29 :=
  Nat.le_antisymm (dimension_le e21) (N21 ▸ lower_bound 21)
theorem exact22 : dimension 22 = 30 :=
  Nat.le_antisymm (dimension_le e22) (N22 ▸ lower_bound 22)
theorem exact24 : dimension 24 = 33 :=
  Nat.le_antisymm (dimension_le e24) (N24 ▸ lower_bound 24)
theorem exact25 : dimension 25 = 34 :=
  Nat.le_antisymm (dimension_le e25) (N25 ▸ lower_bound 25)
theorem exact28 : dimension 28 = 38 :=
  Nat.le_antisymm (dimension_le e28) (N28 ▸ lower_bound 28)
theorem exact31 : dimension 31 = 42 :=
  Nat.le_antisymm (dimension_le e31) (N31 ▸ lower_bound 31)
theorem exact32 : dimension 32 = 43 :=
  Nat.le_antisymm (dimension_le e32) (N32 ▸ lower_bound 32)
theorem exact34 : dimension 34 = 46 :=
  Nat.le_antisymm (dimension_le e34) (N34 ▸ lower_bound 34)
theorem exact37 : dimension 37 = 50 :=
  Nat.le_antisymm (dimension_le e37) (N37 ▸ lower_bound 37)
theorem exact47 : dimension 47 = 63 :=
  Nat.le_antisymm (dimension_le e47) (N47 ▸ lower_bound 47)

set_option maxHeartbeats 4000000

theorem through49 (d : ℕ) (hd : 1 ≤ d) (hmax : d ≤ 49) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  by_cases h : d ≤ 26
  · exact through26 d hd h
  have lower : 27 ≤ d := Nat.lt_of_not_ge h
  refine ⟨lower_bound _,?_⟩
  interval_cases d
  · rw [N27]; exact (dimension_le e27).trans (by decide)
  · rw [N28]; exact (dimension_le e28).trans (by decide)
  · rw [N29]; exact (dimension_le e29).trans (by decide)
  · rw [N30]; exact (dimension_le e30).trans (by decide)
  · rw [N31]; exact (dimension_le e31).trans (by decide)
  · rw [N32]; exact (dimension_le e32).trans (by decide)
  · rw [N33]; exact (dimension_le e33).trans (by decide)
  · rw [N34]; exact (dimension_le e34).trans (by decide)
  · rw [N35]; exact (dimension_le e35).trans (by decide)
  · rw [N36]; exact (dimension_le e36).trans (by decide)
  · rw [N37]; exact (dimension_le e37).trans (by decide)
  · rw [N38]; exact (dimension_le e38).trans (by decide)
  · rw [N39]; exact (dimension_le e39).trans (by decide)
  · rw [N40]; exact (dimension_le e40).trans (by decide)
  · rw [N41]; exact (dimension_le e41).trans (by decide)
  · rw [N42]; exact (dimension_le e42).trans (by decide)
  · rw [N43]; exact (dimension_le e43).trans (by decide)
  · rw [N44]; exact (dimension_le e44).trans (by decide)
  · rw [N45]; exact (dimension_le e45).trans (by decide)
  · rw [N46]; exact (dimension_le e46).trans (by decide)
  · rw [N47]; exact (dimension_le e47).trans (by decide)
  · rw [N48]; exact (dimension_le e48).trans (by decide)
  · rw [N49]; exact (dimension_le e49).trans (by decide)

theorem further (d : ℕ) (hd : d ∈ ([51, 52, 54, 55, 57, 58, 61, 62, 64, 67, 77] : List ℕ)) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine ⟨lower_bound _,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [N51]; exact (dimension_le e51).trans (by decide)
  · rw [N52]; exact (dimension_le e52).trans (by decide)
  · rw [N54]; exact (dimension_le e54).trans (by decide)
  · rw [N55]; exact (dimension_le e55).trans (by decide)
  · rw [N57]; exact (dimension_le e57).trans (by decide)
  · rw [N58]; exact (dimension_le e58).trans (by decide)
  · rw [N61]; exact (dimension_le e61).trans (by decide)
  · rw [N62]; exact (dimension_le e62).trans (by decide)
  · rw [N64]; exact (dimension_le e64).trans (by decide)
  · rw [N67]; exact (dimension_le e67).trans (by decide)
  · rw [N77]; exact (dimension_le e77).trans (by decide)

end TreeAudit.T16Range
