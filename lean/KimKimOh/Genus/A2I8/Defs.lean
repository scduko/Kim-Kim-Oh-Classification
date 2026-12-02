import KimKimOh.Classification.LatticesE
import QuadFormsKB.Literature.ConwaySloane.Mass.Vines

/-!
# `A₂ ⊥ I₈` and `E₇g ⊥ I₂`

The Gram matrices of `A₂ ⊥ I₈` (`gA2I8`: `A₂ = [[2, -1], [-1, 2]]` in coordinates 0, 1, then the
identity on coordinates 2–9) and of `E₇g ⊥ I₂` (`gE7gI2`: `gluedE7.gram` in coordinates 0–7, then
the identity on coordinates 8, 9), both of determinant 3. The genus of `A₂ ⊥ I₈` has mass
`1/123863040 + 1/46448640` (`A2I8.Mass`) and consists of the classes of `A₂ ⊥ I₈`
(`|Aut| = 12·2⁸·8!`) and `E₇g ⊥ I₂` (`|Aut| = 8·5806080`) (`A2I8.Genus`).
-/

open Matrix QuadFormsKB.ConwaySloane.Mass

namespace KimKimOh.A2I8

/-- `A₂ ⊥ I₈`. -/
def gA2I8 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0; -1, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- `E₇g ⊥ I₂`. -/
def gE7gI2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 3, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem gA2I8_transpose : gA2I8ᵀ = gA2I8 := by decide

theorem gE7gI2_transpose : gE7gI2ᵀ = gE7gI2 := by decide

/-- `gA2I8` is block diagonal: `A₂`, then `I₈`. -/
theorem gA2I8_eq_sumI : gA2I8 = sumI !![2, -1; -1, 2] 8 := by decide +kernel

/-- `gE7gI2` is block diagonal: the Gram matrix of `gluedE7`, then `I₂`. -/
theorem gE7gI2_eq_sumI : gE7gI2 = sumI gluedE7.gram 2 := by decide +kernel

end KimKimOh.A2I8
