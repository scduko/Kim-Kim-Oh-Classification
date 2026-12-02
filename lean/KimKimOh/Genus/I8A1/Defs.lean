import KimKimOh.Lattices

/-!
# `I₈ ⊥ A₁`

The Gram matrix `gI8A1 = diag(1, 1, 1, 1, 1, 1, 1, 1, 2)` of `I₈ ⊥ A₁`. Its genus has mass
`1/20643840 + 1/23224320` (`I8A1.Mass`), the classes of `I₈ ⊥ A₁` (`|Aut| = 2·2⁸·8!`) and
`E₇ ⊥ I₂` (`|Aut| = 2903040·8`).
-/

open Matrix

namespace KimKimOh.I8A1

/-- `I₈ ⊥ A₁`. -/
def gI8A1 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2]

theorem gI8A1_transpose : gI8A1ᵀ = gI8A1 := by decide

theorem gI8A1_eq_diagonal : gI8A1 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, 1, 2] := by decide

end KimKimOh.I8A1
