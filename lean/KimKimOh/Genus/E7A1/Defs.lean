import KimKimOh.Genus.KimOh9D8

/-!
# `E₇ ⊥ A₁`

The Gram matrix `gE7A1` of `E₇ ⊥ A₁`, with `E₇` the Cartan matrix
`Classification.Sufficiency7.G7`, the top-left `7 × 7` block of `KimOh9.G` (rows and columns 0–6),
and `A₁ = [2]` (row and column 7). Its genus has mass `1/5806080 = 1/(2·|W(E₇)|)` (`E7A1.Mass`).
-/

open Matrix

namespace KimKimOh.E7A1

open KimOh9

/-- `E₇ ⊥ A₁`. -/
def gE7A1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, 0; 0, 0, 0, 0, 0, 0, 0, 2]

theorem gE7A1_transpose : gE7A1ᵀ = gE7A1 := by decide

end KimKimOh.E7A1
