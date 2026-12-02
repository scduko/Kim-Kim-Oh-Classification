import KimKimOh.UniversalityCriteria.Sufficiency

/-!
# The fourteen classes of Table 1 are distinct

`tests_injective`: no two of the fourteen ternary lattices of Table 1 are isometric.

* The determinants are `1, 3, 9 | 6, 15, 24, 24 | 5, 6, 13 | 7, 18, 28, 39`
  (`Isometric.det_eq`).
* `⟨1, 2, 3⟩` and `⟨2⟩ ⊥ A₂` (determinant 6): the second has no vector of norm 1.
* `⟨3⟩ ⊥ [3,1,3]` and `Γ(3,3,4;1,1,-1)` (determinant 24): the second has no two orthogonal
  vectors of norm 3 (a kernel check over the box given by `bounds_of_certificate`).

The tests are indexed by `Fin 14` (`tests`), and row `i` holds the tests of index in `rowIndex i`
(`testRowList3_eq`).
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

set_option maxRecDepth 10000

/-! ### The tests, indexed -/

/-- The fourteen tests of Table 1, row by row. -/
def tests : Fin 14 → GramLattice (Fin 3) :=
  ![testI3, testI1A2, test133, test123, test3_213, test3_313, testG334m, test1_213, test2A2,
      testG233, test1_214, test233, testG334, testG344]

/-- The indices of the tests of each row. -/
def rowIndex : Fin 6 → List (Fin 14) :=
  ![[0], [1], [2], [3, 4, 5, 6], [7, 8, 9], [10, 11, 12, 13]]

theorem testRowList3_eq (i : Fin 6) : testRowList3 i = (rowIndex i).map tests := by
  fin_cases i <;> rfl

/-- The rows have no index in common. -/
theorem rowIndex_disjoint : ∀ i j : Fin 6, ∀ a ∈ rowIndex i, a ∈ rowIndex j → i = j := by
  decide

/-! ### Determinants -/

/-- The determinants of the tests. -/
def testDet : Fin 14 → ℤ := ![1, 3, 9, 6, 15, 24, 24, 5, 6, 13, 7, 18, 28, 39]

theorem det_tests (a : Fin 14) : (tests a).gram.det = testDet a := by
  fin_cases a <;>
    simp [tests, testDet, testI3, testI1A2, test133, test123, test3_213, test3_313, testG334m,
      test1_213, test2A2, testG233,
      test1_214, test233, testG334, testG344, det_rank3]

/-! ### The two pairs of equal determinant -/

/-- `⟨2⟩ ⊥ A₂` has no vector of norm 1: its norms are even. -/
theorem noUnit_test2A2 : NoUnit test2A2 := by
  intro y hy
  have e : test2A2.quadraticForm y = 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 0 * y 1) := by
    simp [quadraticForm, bilinearForm, test2A2, dotProduct, mulVec, Fin.sum_univ_three]
    ring
  rw [e] at hy
  omega

theorem not_isometric_test123_test2A2 : ¬ test123.Isometric test2A2 := by
  intro h
  refine (noUnit_test2A2.of_isometric h.symm) ![1, 0, 0] ?_
  simp [quadraticForm, bilinearForm, test123, dotProduct, mulVec, Fin.sum_univ_three]

/-- In `Γ(3, 3, 4; 1, 1, -1)` no two vectors of norm 3 are orthogonal. -/
theorem orthogonal3_testG334m : ∀ u ∈ boxL [1, 1, 1], ∀ v ∈ boxL [1, 1, 1],
    bilinearFormL [[3, 1, 1], [1, 3, -1], [1, -1, 4]] u u = 3 →
    bilinearFormL [[3, 1, 1], [1, 3, -1], [1, -1, 4]] v v = 3 →
    bilinearFormL [[3, 1, 1], [1, 3, -1], [1, -1, 4]] u v ≠ 0 := by
  decide +kernel

theorem not_isometric_test3_313_testG334m : ¬ test3_313.Isometric testG334m := by
  intro h
  have hrep := h.symm.represents
  rw [represents_iff_vectors] at hrep
  obtain ⟨x, hx⟩ := hrep
  have h00 : testG334m.bilinearForm (x 0) (x 0) = 3 := by rw [hx]; rfl
  have h11 : testG334m.bilinearForm (x 1) (x 1) = 3 := by rw [hx]; rfl
  have h01 : testG334m.bilinearForm (x 0) (x 1) = 0 := by rw [hx]; rfl
  have hG : matrixL testG334m.gram = [[3, 1, 1], [1, 3, -1], [1, -1, 4]] := by decide +kernel
  have hbox : ∀ y : Fin 3 → ℤ, testG334m.bilinearForm y y = 3 → List.ofFn y ∈
      boxL [1, 1, 1] := fun y hy =>
    mem_boxL (b := ![1, 1, 1]) (bounds_of_certificate testG334m ![1, 1, 1]
      !![11, -5, -4; -5, 11, 4; -4, 4, 8] (d := 24) (N := 3) (by norm_num) (by decide +kernel)
      (by decide +kernel) hy.le)
  refine orthogonal3_testG334m _ (hbox _ h00) _ (hbox _ h11) ?_ ?_ ?_
  · rw [← hG, bilinearFormL_ofFn]
    exact h00
  · rw [← hG, bilinearFormL_ofFn]
    exact h11
  · rw [← hG, bilinearFormL_ofFn]
    exact h01

/-! ### Distinctness -/

/-- **The fourteen tests of Table 1 are pairwise non-isometric.** -/
theorem tests_injective : ∀ a b : Fin 14, (tests a).Isometric (tests b) → a = b := by
  intro a b h
  have hdet := Isometric.det_eq h
  rw [det_tests, det_tests] at hdet
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd hdet (by decide)
    | exact absurd h not_isometric_test123_test2A2
    | exact absurd h.symm not_isometric_test123_test2A2
    | exact absurd h not_isometric_test3_313_testG334m
    | exact absurd h.symm not_isometric_test3_313_testG334m

end UniversalityCriteria

end KimKimOh
