import KimKimOh.UniversalityCriteria.Data
import KimKimOh.UniversalityCriteria.Tests

/-!
# Lemma 3.2: the common exceptions of the four families

For `(W, t) = (I₄ ⊥ [2,1,4], 4), (I₃ ⊥ P₄, 4), (I₄, 3), (I₅, 4)` let `𝓗(W, t)` be the lattices
`W ⊥ K` with `min K ≥ t`. A ternary lattice is represented by no member of `𝓗(W, t)` exactly when
it is isometric to a member of row 3, 4, 5, 6 of Table 1 (`common_exceptions_testRow3_3`, …,
`common_exceptions_testRow3_6`).

* `cover_i`: every ternary lattice is isometric to a member of the row or is represented by a
  member of the family, with a complement of rank at most 3 (`family_cover`, with the
  certificates of `UniversalityCriteria/Data.lean` checked by the kernel: 229 patterns for
  `c ≥ 8` and 1,083 matrices with `c ≤ 7`).
* `excl_i`: no member of the family represents a member of the row (`not_represents_of_exclusionL`,
  twelve kernel searches).
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

set_option maxRecDepth 100000

/-- The first three coordinate vectors of `ℤⁿ`. -/
def eps (n : ℕ) : Fin 3 → Fin n → ℤ := fun i j => if (j : ℕ) = i then 1 else 0

/-! ### The Gram matrices as lists -/

theorem gram3_eq : matrixL host3.gram = gram3 := by decide +kernel
theorem gram4_eq : matrixL host4.gram = gram4 := by decide +kernel
theorem gram5_eq : matrixL host5.gram = gram5 := by decide +kernel
theorem gram6_eq : matrixL host6.gram = gram6 := by decide +kernel

theorem rows3_eq : (testRow3_3.map fun M => matrixL M.gram) = rows3 := by decide +kernel
theorem rows4_eq : (testRow3_4.map fun M => matrixL M.gram) = rows4 := by decide +kernel
theorem rows5_eq : (testRow3_5.map fun M => matrixL M.gram) = rows5 := by decide +kernel
theorem rows6_eq : (testRow3_6.map fun M => matrixL M.gram) = rows6 := by decide +kernel

/-! ### Every other ternary lattice is represented -/

/-- Row 3: every ternary lattice is `⟨1, 3, 3⟩` or is represented by some
`I₄ ⊥ [2,1,4] ⊥ K` with `min K ≥ 4`. -/
theorem cover3 (T : GramLattice (Fin 3)) : (∃ M ∈ testRow3_3, T.Isometric M) ∨
    ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ MinimumGe 4 K ∧
      (host3.orthogonalSum K).Represents T :=
  family_cover host3 4 (by norm_num) (by norm_num) testRow3_3 (eps 6) (by decide +kernel) gram3
    gram3_eq rows3 rows3_eq tail3 small3 (by decide +kernel) (by decide +kernel) T

/-- Row 4: every ternary lattice is on row 4 or is represented by some `I₃ ⊥ P₄ ⊥ K` with
`min K ≥ 4`. -/
theorem cover4 (T : GramLattice (Fin 3)) : (∃ M ∈ testRow3_4, T.Isometric M) ∨
    ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ MinimumGe 4 K ∧
      (host4.orthogonalSum K).Represents T :=
  family_cover host4 4 (by norm_num) (by norm_num) testRow3_4 (eps 6) (by decide +kernel) gram4
    gram4_eq rows4 rows4_eq tail4 small4 (by decide +kernel) (by decide +kernel) T

/-- Row 5: every ternary lattice is on row 5 or is represented by some `I₄ ⊥ K` with
`min K ≥ 3`. -/
theorem cover5 (T : GramLattice (Fin 3)) : (∃ M ∈ testRow3_5, T.Isometric M) ∨
    ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ MinimumGe 3 K ∧
      (host5.orthogonalSum K).Represents T :=
  family_cover host5 3 (by norm_num) (by norm_num) testRow3_5 (eps 4) (by decide +kernel) gram5
    gram5_eq rows5 rows5_eq tail5 small5 (by decide +kernel) (by decide +kernel) T

/-- Row 6: every ternary lattice is on row 6 or is represented by some `I₅ ⊥ K` with
`min K ≥ 4`. -/
theorem cover6 (T : GramLattice (Fin 3)) : (∃ M ∈ testRow3_6, T.Isometric M) ∨
    ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ MinimumGe 4 K ∧
      (host6.orthogonalSum K).Represents T :=
  family_cover host6 4 (by norm_num) (by norm_num) testRow3_6 (eps 5) (by decide +kernel) gram6
    gram6_eq rows6 rows6_eq tail6 small6 (by decide +kernel) (by decide +kernel) T

/-! ### The rows are not represented -/

/-- The exclusion search for `I₄ ⊥ [2,1,4]` and norms at most 3. -/
theorem exclusion3_of {a b c u v w : ℤ} (hat : a < 4) (haN : a ≤ 3) (hbN : b ≤ 3) (hcN : c ≤ 3)
    (T : GramLattice (Fin 3)) (hT : T.gram = !![a, u, v; u, b, w; v, w, c])
    (h : exclusionL gram3 [1, 1, 1, 1, 1, 1] 3 4 a b c u v w = true) {m : ℕ}
        (K : GramLattice (Fin m))
    (hK : MinimumGe 4 K) : ¬ (host3.orthogonalSum K).Represents T :=
  not_represents_of_exclusionL host3 hat T hT 3 haN hbN hcN ![1, 1, 1, 1, 1, 1]
    !![7, 0, 0, 0, 0, 0; 0, 7, 0, 0, 0, 0; 0, 0, 7, 0, 0, 0; 0, 0, 0, 7, 0, 0; 0, 0, 0, 0, 4, -1;
      0, 0, 0, 0, -1, 2] 7 (by norm_num) (by decide +kernel) (by decide +kernel) gram3 gram3_eq
    [1, 1, 1, 1, 1, 1] (by decide +kernel) h K hK

/-- The exclusion search for `I₃ ⊥ P₄` and norms at most 4. -/
theorem exclusion4_of {a b c u v w : ℤ} (hat : a < 4) (haN : a ≤ 4) (hbN : b ≤ 4) (hcN : c ≤ 4)
    (T : GramLattice (Fin 3)) (hT : T.gram = !![a, u, v; u, b, w; v, w, c])
    (h : exclusionL gram4 [2, 2, 2, 1, 1, 1] 4 4 a b c u v w = true) {m : ℕ}
        (K : GramLattice (Fin m))
    (hK : MinimumGe 4 K) : ¬ (host4.orthogonalSum K).Represents T :=
  not_represents_of_exclusionL host4 hat T hT 4 haN hbN hcN ![2, 2, 2, 1, 1, 1]
    !![10, 0, 0, 0, 0, 0; 0, 10, 0, 0, 0, 0; 0, 0, 10, 0, 0, 0; 0, 0, 0, 7, -4, 1;
      0, 0, 0, -4, 8, -2; 0, 0, 0, 1, -2, 3] 10 (by norm_num) (by decide +kernel)
    (by decide +kernel) gram4 gram4_eq [2, 2, 2, 1, 1, 1] (by decide +kernel) h K hK

/-- The exclusion search for `I₄` and norms at most 3. -/
theorem exclusion5_of {a b c u v w : ℤ} (hat : a < 3) (haN : a ≤ 3) (hbN : b ≤ 3) (hcN : c ≤ 3)
    (T : GramLattice (Fin 3)) (hT : T.gram = !![a, u, v; u, b, w; v, w, c])
    (h : exclusionL gram5 [1, 1, 1, 1] 3 3 a b c u v w = true) {m : ℕ} (K : GramLattice (Fin m))
    (hK : MinimumGe 3 K) : ¬ (host5.orthogonalSum K).Represents T :=
  not_represents_of_exclusionL host5 hat T hT 3 haN hbN hcN ![1, 1, 1, 1] 1 1 one_pos
    (by decide +kernel) (by decide +kernel) gram5 gram5_eq [1, 1, 1, 1] (by decide +kernel) h K hK

/-- The exclusion search for `I₅` and norms at most 4. -/
theorem exclusion6_of {a b c u v w : ℤ} (hat : a < 4) (haN : a ≤ 4) (hbN : b ≤ 4) (hcN : c ≤ 4)
    (T : GramLattice (Fin 3)) (hT : T.gram = !![a, u, v; u, b, w; v, w, c])
    (h : exclusionL gram6 [2, 2, 2, 2, 2] 4 4 a b c u v w = true) {m : ℕ} (K : GramLattice (Fin m))
    (hK : MinimumGe 4 K) : ¬ (host6.orthogonalSum K).Represents T :=
  not_represents_of_exclusionL host6 hat T hT 4 haN hbN hcN ![2, 2, 2, 2, 2] 1 1 one_pos
    (by decide +kernel) (by decide +kernel) gram6 gram6_eq [2, 2, 2, 2, 2] (by decide +kernel) h K
    hK

/-! The twelve searches, one kernel check each. -/

set_option maxHeartbeats 4000000 in
theorem exclusionL_test133 : exclusionL gram3 [1, 1, 1, 1, 1, 1] 3 4 1 3 3 0 0 0 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_test123 : exclusionL gram4 [2, 2, 2, 1, 1, 1] 4 4 1 2 3 0 0 0 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_test3_213 : exclusionL gram4 [2, 2, 2, 1, 1, 1] 4 4 2 3 3 1 0 0 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_test3_313 : exclusionL gram4 [2, 2, 2, 1, 1, 1] 4 4 3 3 3 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_testG334m : exclusionL gram4 [2, 2, 2, 1, 1, 1] 4 4 3 3 4 1 1 (-1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_test1_213 : exclusionL gram5 [1, 1, 1, 1] 3 3 1 2 3 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_test2A2 : exclusionL gram5 [1, 1, 1, 1] 3 3 2 2 2 1 0 0 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_testG233 : exclusionL gram5 [1, 1, 1, 1] 3 3 2 3 3 0 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_test1_214 : exclusionL gram6 [2, 2, 2, 2, 2] 4 4 1 2 4 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_test233 : exclusionL gram6 [2, 2, 2, 2, 2] 4 4 2 3 3 0 0 0 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_testG334 : exclusionL gram6 [2, 2, 2, 2, 2] 4 4 3 3 4 1 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exclusionL_testG344 : exclusionL gram6 [2, 2, 2, 2, 2] 4 4 3 4 4 1 1 1 = true := by
  decide +kernel

/-- No `I₄ ⊥ [2,1,4] ⊥ K` with `min K ≥ 4` represents `⟨1, 3, 3⟩`. -/
theorem exclusion3 : ∀ M ∈ testRow3_3, ∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 4 K →
    ¬ (host3.orthogonalSum K).Represents M := by
  intro M hM m K hK
  simp only [testRow3_3, List.mem_cons, List.not_mem_nil, or_false] at hM
  subst hM
  exact exclusion3_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test133 K hK

/-- No `I₃ ⊥ P₄ ⊥ K` with `min K ≥ 4` represents a member of row 4. -/
theorem exclusion4 : ∀ M ∈ testRow3_4, ∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 4 K →
    ¬ (host4.orthogonalSum K).Represents M := by
  intro M hM m K hK
  simp only [testRow3_4, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact exclusion4_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test123 K hK
  · exact exclusion4_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test3_213 K hK
  · exact exclusion4_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test3_313 K hK
  · exact exclusion4_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_testG334m K hK

/-- No `I₄ ⊥ K` with `min K ≥ 3` represents a member of row 5. -/
theorem exclusion5 : ∀ M ∈ testRow3_5, ∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 3 K →
    ¬ (host5.orthogonalSum K).Represents M := by
  intro M hM m K hK
  simp only [testRow3_5, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl
  · exact exclusion5_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test1_213 K hK
  · exact exclusion5_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test2A2 K hK
  · exact exclusion5_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_testG233 K hK

/-- No `I₅ ⊥ K` with `min K ≥ 4` represents a member of row 6. -/
theorem exclusion6 : ∀ M ∈ testRow3_6, ∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 4 K →
    ¬ (host6.orthogonalSum K).Represents M := by
  intro M hM m K hK
  simp only [testRow3_6, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact exclusion6_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test1_214 K hK
  · exact exclusion6_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_test233 K hK
  · exact exclusion6_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_testG334 K hK
  · exact exclusion6_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ rfl
      exclusionL_testG344 K hK

/-! ### Lemma 3.2 -/

/-- The common exceptions of a family are the lattices isometric to a member of its row, given
the cover and the exclusion. -/
theorem common_exceptions {n : ℕ} {W : GramLattice (Fin n)} {t : ℤ}
    {D : List (GramLattice (Fin 3))}
    (hcover : ∀ T : GramLattice (Fin 3), (∃ M ∈ D, T.Isometric M) ∨
      ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ MinimumGe t K ∧ (W.orthogonalSum K).Represents T)
    (hexcl : ∀ M ∈ D, ∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe t K →
      ¬ (W.orthogonalSum K).Represents M)
    (T : GramLattice (Fin 3)) :
    (∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe t K → ¬ (W.orthogonalSum K).Represents T) ↔
      ∃ M ∈ D, T.Isometric M := by
  constructor
  · intro h
    rcases hcover T with hiso | ⟨m, K, -, hK, hrep⟩
    · exact hiso
    · exact absurd hrep (h m K hK)
  · rintro ⟨M, hM, hiso⟩ m K hK hrep
    exact hexcl M hM m K hK (hrep.trans hiso.represents)

/-- **Lemma 3.2, row 3.** The common exceptions of `𝓗(I₄ ⊥ [2,1,4], 4)` are `⟨1, 3, 3⟩`. -/
theorem common_exceptions_testRow3_3 (T : GramLattice (Fin 3)) :
    (∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 4 K → ¬ (host3.orthogonalSum K).Represents T) ↔
      ∃ M ∈ testRow3_3, T.Isometric M :=
  common_exceptions cover3 exclusion3 T

/-- **Lemma 3.2, row 4.** The common exceptions of `𝓗(I₃ ⊥ P₄, 4)` are the lattices of row 4. -/
theorem common_exceptions_testRow3_4 (T : GramLattice (Fin 3)) :
    (∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 4 K → ¬ (host4.orthogonalSum K).Represents T) ↔
      ∃ M ∈ testRow3_4, T.Isometric M :=
  common_exceptions cover4 exclusion4 T

/-- **Lemma 3.2, row 5.** The common exceptions of `𝓗(I₄, 3)` are the lattices of row 5. -/
theorem common_exceptions_testRow3_5 (T : GramLattice (Fin 3)) :
    (∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 3 K → ¬ (host5.orthogonalSum K).Represents T) ↔
      ∃ M ∈ testRow3_5, T.Isometric M :=
  common_exceptions cover5 exclusion5 T

/-- **Lemma 3.2, row 6.** The common exceptions of `𝓗(I₅, 4)` are the lattices of row 6. -/
theorem common_exceptions_testRow3_6 (T : GramLattice (Fin 3)) :
    (∀ (m : ℕ) (K : GramLattice (Fin m)), MinimumGe 4 K → ¬ (host6.orthogonalSum K).Represents T) ↔
      ∃ M ∈ testRow3_6, T.Isometric M :=
  common_exceptions cover6 exclusion6 T

end UniversalityCriteria

end KimKimOh
