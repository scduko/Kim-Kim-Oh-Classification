import KimKimOh.Classification.Candidates4
import KimKimOh.Classification.Inputs
import KimKimOh.Genus.KimOh9
import KimKimOh.Classification.KimOh
import KimKimOh.Main
import KimKimOh.Genus.Kko113
import KimKimOh.Genus.Kko112
import KimKimOh.Genus.ClassNumberOne2
import KimKimOh.Genus.ClassNumberOne3
import KimKimOh.Genus.List4.I7
import KimKimOh.Genus.List4.I6A1
import KimKimOh.Genus.List4.I5A2
import KimKimOh.Genus.List5.I8
import KimKimOh.Classification.Distinct

/-!
# The classification for `n ≤ 5` (KKO, Theorem 1 and Proposition 3)

Every lattice on `list2`, …, `list5` is universal:

* the lattices of class number 1, from `LocalGlobal` and `LocallyUniversal` (`cno2_isUniversal`,
  `cno3_isUniversal`, `List4`, `List5.I8`);
* `⟨1,1,2⟩ ⊥ A₂` and `⟨1,1,3⟩ ⊥ A₂`, by KKO, Theorem 1 (`kko112_universal`, `kko113_universal`);
* `I₄ ⊥ A₁ ⊥ ⟨3⟩` and `I₇ ⊥ A₁`, as complements of `A₁ ⊥ A₂` and `A₁` in `I₉`
  (`represents_compl_A1A2`, `represents_compl_A1`), by Kim–Oh's theorem that `I₉` represents every
  senary lattice of even determinant (`KimOh9.kimOh9`);
* the two starred senary lattices `L₆ ≅ ⟨1⟩ ⊥ ⟨1,1,2⟩ ⊥ A₂` and `L₉ ≅ ⟨1⟩ ⊥ ⟨1,1,3⟩ ⊥ A₂`, from
  Theorem 1.2.

With the candidate theorems this gives `ClassificationStatement n u(n) list_n` for `n ≤ 5`
(`classification_2`, …, `classification_5`, together `classification_le_5`), without
hypotheses; with the distinctness of the entries (`Classification/Distinct.lean`) it gives the
number of classes (`classification_count`, `Classification/Main.lean`).

These are in the namespace `KimKimOh.Classification`; the representation lemma `kimOh9_le` is
general.
-/

namespace KimKimOh

open Matrix GramLattice

set_option maxRecDepth 10000

/-- Kim–Oh's theorem for ranks at most six: pad with `I_{6-k}`. -/
theorem kimOh9_le (h9 : ∀ ℓ : GramLattice (Fin 6),
    2 ∣ ℓ.gram.det → (standardLattice 9).Represents ℓ)
    {k : ℕ} (hk : k ≤ 6) (ℓ : GramLattice (Fin k)) (hd : 2 ∣ ℓ.gram.det) :
    (standardLattice 9).Represents ℓ := by
  have e : 6 - k + k = 6 := by omega
  set P := orthogonalSumFin (standardLattice (6 - k)) ℓ
  have h1 := h9 (P.reindex (finCongr e)) (by
    rw [reindex_gram, det_submatrix_equiv_self, det_orthogonalSumFin, det_standardLattice, one_mul]
    exact hd)
  refine h1.trans ((P.isometric_reindex (finCongr e)).symm.represents.trans ?_)
  exact (isometric_orthogonalSumFin _ _).symm.represents.trans (represents_orthogonalSum_right _ _)

namespace Classification

/-- A candidate theorem and the universality of the listed lattices give the classification. -/
theorem classificationStatement_of {n u : ℕ} {list : List (GramLattice (Fin u))}
    (hcand : ∀ {r : ℕ} (L : GramLattice (Fin r)), L.IsUniversal n →
      u ≤ r ∧ (r = u → ∃ M ∈ list, L.Isometric M))
    (hsuff : ∀ M ∈ list, M.IsUniversal n) : ClassificationStatement n u list := by
  refine ⟨fun r hr L hL => absurd (hcand L hL).1 (by omega),
      fun L => ⟨fun hL => (hcand L hL).2 rfl, ?_⟩⟩
  rintro ⟨M, hM, hiso⟩
  exact hiso.isUniversal_iff.mpr (hsuff M hM)

/-! ### Kim–Oh -/

/-- `I₄ ⊥ A₁ ⊥ ⟨3⟩` is 3-universal (KKO, proof of Proposition 3). -/
theorem isUniversal_I4A13
    (h9 : ∀ ℓ : GramLattice (Fin 6), 2 ∣ ℓ.gram.det → (standardLattice 9).Represents ℓ) :
    (diagonalLatticeFin ![1, 1, 1, 1, 2, 3]).IsUniversal 3 := by
  intro m hm ℓ
  refine represents_compl_A1A2 ℓ (kimOh9_le h9 (by omega) _ ?_)
  rw [det_orthogonalSumFin, det_orthogonalSumFin, det_rootA1, det_rootA2]
  exact Dvd.intro (ℓ.gram.det * 3) (by ring)

/-- `I₇ ⊥ A₁` is 5-universal (KKO, proof of Proposition 3). -/
theorem isUniversal_I7A1
    (h9 : ∀ ℓ : GramLattice (Fin 6), 2 ∣ ℓ.gram.det → (standardLattice 9).Represents ℓ) :
    (orthogonalSumFin (standardLattice 7) rootA1).IsUniversal 5 := by
  intro m hm ℓ
  refine represents_compl_A1 ℓ (kimOh9_le h9 (by omega) _ ?_)
  rw [det_orthogonalSumFin, det_rootA1]
  exact Dvd.intro ℓ.gram.det (by ring)

/-! ### Identifications -/

theorem id3_I4A13 :
    (orthogonalSumFin (standardLattice 1) (diagonalLatticeFin ![1, 1, 1, 2, 3])).Isometric
    (diagonalLatticeFin ![1, 1, 1, 1, 2, 3]) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

/-- `L₆ = I₃ ⊥ A₁ ⊥ A₂ ≅ ⟨1⟩ ⊥ ⟨1,1,2⟩ ⊥ A₂`. -/
theorem id3_L6 : L6.Isometric (orthogonalSumFin (standardLattice 1)
    (orthogonalSumFin (diagonalLatticeFin ![1, 1, 2]) rootA2)) :=
  (L6.isometric_reindex ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
    finSumFinEquiv)).trans
    (isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel))

/-- The permutation of `Fin 6` taking `I₃ ⊥ A₂ ⊥ ⟨3⟩` to `⟨1,1,1,3⟩ ⊥ A₂`. -/
def perm9 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i = ![0, 1, 2, 5, 3, 4] j then 1 else 0

/-- `L₉ = I₃ ⊥ A₂ ⊥ ⟨3⟩ ≅ ⟨1⟩ ⊥ ⟨1,1,3⟩ ⊥ A₂`. -/
theorem id3_L9 : L9.Isometric (orthogonalSumFin (standardLattice 1)
    (orthogonalSumFin (diagonalLatticeFin ![1, 1, 3]) rootA2)) :=
  (L9.isometric_reindex ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
    finSumFinEquiv)).trans
    (isometric_of_matrices _ _ perm9 perm9ᵀ (by decide +kernel) (by decide +kernel))

/-! ### Sufficiency -/

/-- **Kim–Kim–Oh, Theorem 1 (sufficiency): every lattice of `list2` is 2-universal.** -/
theorem isUniversal_list2 : ∀ M ∈ list2, M.IsUniversal 2 := by
  have cno := cno2_isUniversal
  intro M hM
  simp only [list2, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cno _ (by simp [classNumberOne2])
  · exact cno _ (by simp [classNumberOne2])
  · exact cno _ (by simp [classNumberOne2])
  · exact cno _ (by simp [classNumberOne2])
  · exact cno _ (by simp [classNumberOne2])
  · exact cno _ (by simp [classNumberOne2])
  · exact cno _ (by simp [classNumberOne2])
  · exact (isometric_orthogonalSumFin _ _).isUniversal_iff.mp kko112_universal
  · exact (isometric_orthogonalSumFin _ _).isUniversal_iff.mp kko113_universal
  · exact cno _ (by simp [classNumberOne2])
  · exact cno _ (by simp [classNumberOne2])

/-- **Kim–Kim–Oh, Theorem 1: the classification for `n = 2`**, without hypotheses: no lattice of
rank at most 4 is 2-universal, and a quinary lattice is 2-universal if and only if it is isometric
to one of the eleven lattices of `list2`. -/
theorem classification_2 : ClassificationStatement 2 5 list2 :=
  classificationStatement_of candidates_2 isUniversal_list2

/-- **Kim–Kim–Oh, Proposition 3: every lattice of `list4` is 4-universal**: `I₇`, `I₆ ⊥ A₁` and
`I₅ ⊥ A₂` have class number 1 and are locally 4-universal. -/
theorem isUniversal_list4 : ∀ M ∈ list4, M.IsUniversal 4 := by
  intro M hM
  simp only [list4, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl
  · exact List4.I7.isUniversal
  · exact List4.I6A1.isUniversal
  · exact List4.I5A2.isUniversal

/-- **The classification for `n = 4`**, without hypotheses: no lattice of rank at most 6 is
4-universal, and a lattice of rank 7 is 4-universal if and only if it is isometric to `I₇`,
`I₆ ⊥ A₁` or `I₅ ⊥ A₂`. -/
theorem classification_4 : ClassificationStatement 4 7 list4 :=
  classificationStatement_of candidates_4 isUniversal_list4


theorem isUniversal_list3 : ∀ M ∈ list3, M.IsUniversal 3 := by
  have cno := cno3_isUniversal
  intro M hM
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
  simp only [list2, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cno _ (by simp [classNumberOne3base])
  · exact cno _ (by simp [classNumberOne3base])
  · exact cno _ (by simp [classNumberOne3base])
  · exact cno _ (by simp [classNumberOne3base])
  · exact id3_I4A13.isUniversal_iff.mpr (isUniversal_I4A13 KimOh9.kimOh9)
  · exact cno _ (by simp [classNumberOne3base])
  · exact cno _ (by simp [classNumberOne3base])
  · exact id3_L6.isUniversal_iff.mp starredCases.1
  · exact id3_L9.isUniversal_iff.mp starredCases.2.1
  · exact cno _ (by simp [classNumberOne3base])
  · exact cno _ (by simp [classNumberOne3base])

theorem isUniversal_list5 : ∀ M ∈ list5, M.IsUniversal 5 := by
  intro M hM
  simp only [list5, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl
  · exact List5.I8.isUniversal
  · exact isUniversal_I7A1 KimOh9.kimOh9

/-- **Kim–Kim–Oh, Proposition 3: the classification for `n = 3`**, without hypotheses: no lattice
of rank at most 5 is 3-universal, and a senary lattice is 3-universal if and only if it is isometric
to `⟨1⟩ ⊥ N` for one of the eleven lattices `N` of `list2` (the starred cases by Theorem 1.2). -/
theorem classification_3 : ClassificationStatement 3 6 list3 :=
  classificationStatement_of candidates_3 isUniversal_list3

/-- **The classification for `n = 5`**, without hypotheses: no lattice of rank at most 7 is
5-universal, and a lattice of rank 8 is 5-universal if and only if it is isometric to `I₈` or
`I₇ ⊥ A₁` (`I₆ ⊥ A₂` is not, by Theorem 1.2). -/
theorem classification_5 : ClassificationStatement 5 8 list5 :=
  classificationStatement_of candidates_5 isUniversal_list5

/-- **The classification for `2 ≤ n ≤ 5`** (Kim–Kim–Oh; the starred cases by Theorem 1.2,
`starredCases`; `I₄ ⊥ A₁ ⊥ ⟨3⟩` and `I₇ ⊥ A₁` by Kim–Oh's theorem on `I₉`, `KimOh9.kimOh9`), without
hypotheses. -/
theorem classification_le_5 :
    ClassificationStatement 2 5 list2 ∧ ClassificationStatement 3 6 list3 ∧
      ClassificationStatement 4 7 list4 ∧ ClassificationStatement 5 8 list5 :=
  ⟨classification_2, classification_3, classification_4, classification_5⟩

end Classification

end KimKimOh
