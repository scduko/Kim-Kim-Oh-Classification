import KimKimOh.Lattices
import KimKimOh.Lambda117.Core

/-!
# Theorem 1.2(iii): `I₆ ⊥ A₂` is not 5-universal (`sec:five`)

Proposition 5.1, `prop:exception` (`not_represents_Lambda117`): the lattice `I₆ ⊥ A₂` does not
represent the positive-definite quinary lattice `Λ₁₁₇` of determinant 117 (`Lambda117`). The
argument is in `KimKimOh.Lambda117.Core`, at the level of Gram matrices; this file transfers it to
`GramLattice`. It uses no hypotheses.
-/

namespace KimKimOh

open Matrix GramLattice

/-- The quinary lattice `Λ₁₁₇` of Proposition 5.1, of determinant 117. Its leading principal
minors are `2, 3, 4, 21, 117`; positive definiteness is shown by the factorization
`T = Uᵀ diag(2, 3/2, 4/3, 21/4, 39/7) U`. -/
def Lambda117 : GramLattice (Fin 5) where
  gram := Lambda117.gramT
  posDef := posDef_of_ldl (d := ![2, 3 / 2, 4 / 3, 21 / 4, 39 / 7])
    (U := Matrix.of ![![1, -1 / 2, 0, 1 / 2, 0],
                      ![0, 1, -2 / 3, 1 / 3, 2 / 3],
                      ![0, 0, 1, 1 / 4, 1 / 2],
                      ![0, 0, 0, 1, -2 / 7],
                      ![0, 0, 0, 0, 1]])
    (V := Matrix.of ![![1, 1 / 2, 1 / 3, -3 / 4, -5 / 7],
                      ![0, 1, 2 / 3, -1 / 2, -8 / 7],
                      ![0, 0, 1, -1 / 4, -4 / 7],
                      ![0, 0, 0, 1, 2 / 7],
                      ![0, 0, 0, 0, 1]])
    (by intro i; fin_cases i <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_five])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Lambda117.gramT, Matrix.mul_apply, Fin.sum_univ_five, diagonal])

theorem I6A2_gram : I6A2.gram = Lambda117.gramL := by
  simp [I6A2, standardLattice, diagonalLattice, rootA2, Lambda117.gramL, Lambda117.gramA2]

/-- **Proposition 5.1** (`prop:exception`). `I₆ ⊥ A₂` does not represent `Λ₁₁₇`. -/
theorem not_represents_Lambda117 : ¬ I6A2.Represents Lambda117 := by
  rintro ⟨X, hX⟩
  rw [I6A2_gram] at hX
  exact Lambda117.not_represents X hX

/-- **Theorem 1.2(iii).** `I₆ ⊥ A₂` is not 5-universal. -/
theorem not_isUniversal_I6A2 : ¬ I6A2.IsUniversal 5 :=
  fun h => not_represents_Lambda117 (h le_rfl Lambda117)

end KimKimOh
