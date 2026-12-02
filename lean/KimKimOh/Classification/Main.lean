import KimKimOh.Classification.Sufficiency6.E7I6
import KimKimOh.Classification.Sufficiency6.E6I7
import KimKimOh.Classification.Sufficiency7
import KimKimOh.Classification.Candidates6
import KimKimOh.Classification.Distinct

/-!
# The classification of `n`-universal lattices of minimal rank, `2 ≤ n ≤ 8`

* `n ≤ 5`: `classification_le_5` (Kim–Kim–Oh, with Theorem 1.2);
* `n = 6`: `classification_6`, from the 6-universality of `E₆ ⊥ I₇`
  (`Sufficiency6.isUniversal_E6I7`, Oh's Theorem 2.5) and of `E₇ ⊥ I₆`
  (`Sufficiency6.isUniversal_E7I6`, Oh's Theorem 2.3);
* `n = 7`: `classification_7`;
* `n = 8`: `classification_8`.

`classification_le_8` assembles `ClassificationLe8Statement`, without hypotheses, and
`classification_count` counts the classes: 11, 11, 3, 2, 2, 3 and 1 for `n = 2, …, 8`.
-/

namespace KimKimOh.Classification

open GramLattice

/-- **The classification for `n = 6`** (Oh, Theorems 2.3 and 2.5). -/
theorem classification_6 : ClassificationStatement 6 13 list6 :=
  classificationStatement_of candidates_6 fun M hM => by
    simp only [list6, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · exact Sufficiency6.isUniversal_E6I7
    · exact Sufficiency6.isUniversal_E7I6

/-- **The classification of `n`-universal lattices of minimal rank for `2 ≤ n ≤ 8`.** -/
theorem classification_le_8 : ClassificationLe8Statement :=
  ⟨classification_le_5.1, classification_le_5.2.1, classification_le_5.2.2.1,
    classification_le_5.2.2.2, classification_6, classification_7, classification_8⟩

/-! ### Distinctness and the number of classes -/

theorem dets_list6 : list6.map (fun L => L.gram.det) = [3, 2] := by
  simp only [list6, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨(det_orthogonalSumFin rootE6 (standardLattice 7)).trans
      (by rw [det_standardLattice, rootE6_det]; rfl),
    (det_orthogonalSumFin rootE7 (standardLattice 6)).trans
      (by rw [det_standardLattice, rootE7_det]; rfl)⟩

theorem dets_list7 : list7.map (fun L => L.gram.det) = [1, 2, 3] := by
  simp only [list7, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨(det_orthogonalSumFin rootE8 (standardLattice 7)).trans
      (by rw [det_standardLattice, rootE8_det]; rfl),
    (det_orthogonalSumFin rootE7 (standardLattice 8)).trans
      (by rw [det_standardLattice, rootE7_det]; rfl),
    (det_orthogonalSumFin gluedE7 (standardLattice 7)).trans
      (by rw [det_standardLattice, gluedE7_det]; rfl)⟩

theorem list6_pairwise : list6.Pairwise fun L M => ¬ L.Isometric M := by
  have hd := dets_list6
  simp only [list6, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨d0, d1⟩ := hd
  refine pairwise_of_dets ?_
  simp [list6, d0, d1]

theorem list7_pairwise : list7.Pairwise fun L M => ¬ L.Isometric M := by
  have hd := dets_list7
  simp only [list7, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨d0, d1, d2⟩ := hd
  refine pairwise_of_dets ?_
  simp [list7, d0, d1, d2]

theorem list8_pairwise : list8.Pairwise fun L M => ¬ L.Isometric M := by
  simp [list8]

/-- **The number of classes.** There are exactly 11, 11, 3, 2, 2, 3 and 1 isometry classes of
`n`-universal lattices of rank `u_ℤ(n)` for `n = 2, …, 8`: the lists classify them, and their
entries are pairwise non-isometric. -/
theorem classification_count :
    (universalClasses 2 5).ncard = 11 ∧ (universalClasses 3 6).ncard = 11 ∧
      (universalClasses 4 7).ncard = 3 ∧ (universalClasses 5 8).ncard = 2 ∧
      (universalClasses 6 13).ncard = 2 ∧ (universalClasses 7 15).ncard = 3 ∧
      (universalClasses 8 16).ncard = 1 :=
  ⟨ncard_universalClasses classification_2 list2_pairwise,
    ncard_universalClasses classification_3 list3_pairwise,
    ncard_universalClasses classification_4 list4_pairwise,
    ncard_universalClasses classification_5 list5_pairwise,
    ncard_universalClasses classification_6 list6_pairwise,
    ncard_universalClasses classification_7 list7_pairwise,
    ncard_universalClasses classification_8 list8_pairwise⟩

end KimKimOh.Classification
