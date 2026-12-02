import KimKimOh.Classification.LatticesE
import QuadFormsKB.Literature.ConwaySloane.Mass.Vines

/-!
# `E₆ ⊥ I₂` and `⟨3⟩ ⊥ I₇`

`G6` is the Cartan matrix of `E₆` (`rootE6`, Bourbaki numbering), the top-left `6 × 6` block of the
Cartan matrix `Classification.Sufficiency7.G7` of `E₇`. The genus of `⟨3⟩ ⊥ I₇` (`g3I7`) consists of
the classes of `⟨3⟩ ⊥ I₇` and `E₆ ⊥ I₂` (`gE6I2`) (`E6I2.Genus`).
-/

open Matrix QuadFormsKB.ConwaySloane.Mass

namespace KimKimOh.E6I2

/-- The Cartan matrix of `E₆`. -/
def G6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0, -1, 0, 0, 0; 0, 2, 0, -1, 0, 0; -1, 0, 2, -1, 0, 0; 0, -1, -1, 2, -1, 0;
    0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, -1, 2]

theorem rootE6_gram : rootE6.gram = G6 := rfl

theorem G6_transpose : G6ᵀ = G6 := by decide

/-- `E₆ ⊥ I₂`. -/
abbrev gE6I2 : Matrix (Fin (6 + 2)) (Fin (6 + 2)) ℤ := sumI G6 2

/-- `⟨3⟩ ⊥ I₇`. -/
abbrev g3I7 : Matrix (Fin (1 + 7)) (Fin (1 + 7)) ℤ := sumI !![3] 7

end KimKimOh.E6I2
