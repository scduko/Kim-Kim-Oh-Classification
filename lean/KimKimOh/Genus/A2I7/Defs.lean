import KimKimOh.Classification.LatticesE
import QuadFormsKB.Literature.ConwaySloane.Mass.Vines

/-!
# `A₂ ⊥ I₇` and `E₇g ⊥ I₁`

The Gram matrices of `A₂ ⊥ I₇` (`gA2I7`: `A₂ = [[2, -1], [-1, 2]]` in coordinates 0, 1, then the
identity on coordinates 2–8) and of `E₇g ⊥ I₁` (`gE7gI1`: `gluedE7.gram` in coordinates 0–7, then
`1` in coordinate 8), both of determinant 3. The genus of `A₂ ⊥ I₇` has mass
`1/7741440 + 1/11612160` (`A2I7.Mass`) and consists of the classes of `A₂ ⊥ I₇` (`|Aut| = 12·2⁷·7!`)
and `E₇g ⊥ I₁` (`|Aut| = 2·5806080`) (`A2I7.Genus`).
-/

open Matrix QuadFormsKB.ConwaySloane.Mass

namespace KimKimOh.A2I7

/-- `A₂ ⊥ I₇`. -/
def gA2I7 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0; -1, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- `E₇g ⊥ I₁`. -/
def gE7gI1 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, 0, 0, -1, 2, 1, 0; 0, 0, 0, 0, 0, 0, 1, 3, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem gA2I7_transpose : gA2I7ᵀ = gA2I7 := by decide

theorem gE7gI1_transpose : gE7gI1ᵀ = gE7gI1 := by decide

/-- `gA2I7` is block diagonal: `A₂`, then `I₇`. -/
theorem gA2I7_eq_sumI : gA2I7 = sumI !![2, -1; -1, 2] 7 := by decide +kernel

/-- `gE7gI1` is block diagonal: the Gram matrix of `gluedE7`, then `I₁`. -/
theorem gE7gI1_eq_sumI : gE7gI1 = sumI gluedE7.gram 1 := by decide +kernel

end KimKimOh.A2I7
