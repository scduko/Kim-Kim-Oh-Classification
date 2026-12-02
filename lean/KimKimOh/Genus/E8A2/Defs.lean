import KimKimOh.Genus.KimOh9D8

/-!
# `E₈ ⊥ A₂`

The Gram matrix `gE8A2` of `E₈ ⊥ A₂`, with `E₈` in the coordinates of QuadFormsKB's `e8Data`
(`KimOh9.G`, rows and columns 0–7) and `A₂ = [[2, −1], [−1, 2]]` (rows and columns 8, 9). The
genus of `E₈ ⊥ A₂` has one class (`E8A2.Mass`, `E8A2.Aut`); it represents the lattices `u^⊥` of
the hard case of `n = 8` (`docs/CLASSIFICATION.md`, section *Oh's Theorem 3.1 and the case
`⟨9⟩ ⊥ I₈`*).
-/

open Matrix

namespace KimKimOh.E8A2

open KimOh9

/-- `E₈ ⊥ A₂`. -/
def gE8A2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2, -1;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

/-- `A₂`. -/
def gA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

theorem gE8A2_transpose : gE8A2ᵀ = gE8A2 := by decide

end KimKimOh.E8A2
