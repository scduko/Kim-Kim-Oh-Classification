import KimKimOh.UniversalityCriteria.Basic

/-!
# The fourteen ternary tests and the four hosts

The rows of Table 1 of *Minimal criteria for 3-universality*, as lists of ternary lattices
`Γ(a, b, c; u, v, w)` (`ofGram3`), in the order of the paper:

| Row | Binary test | Unit lift | Other ternaries |
| --- | --- | --- | --- |
| 1 | `I₂` | `I₃` | |
| 2 | `A₂` | `⟨1⟩ ⊥ A₂` | |
| 3 | `⟨3, 3⟩` | `⟨1, 3, 3⟩` | |
| 4 | `⟨2, 3⟩` | `⟨1, 2, 3⟩` | `⟨3⟩ ⊥ [2,1,3]`, `⟨3⟩ ⊥ [3,1,3]`, `Γ(3,3,4;1,1,-1)` |
| 5 | `[2,1,3]` | `⟨1⟩ ⊥ [2,1,3]` | `⟨2⟩ ⊥ A₂`, `Γ(2,3,3;0,1,1)` |
| 6 | `[2,1,4]` | `⟨1⟩ ⊥ [2,1,4]` | `⟨2,3,3⟩`, `Γ(3,3,4;1,1,1)`, `Γ(3,4,4;1,1,1)` |

The Gram matrices are those of the supplement (`Ternary_criteria_48.csv`): for instance
`⟨3⟩ ⊥ [2,1,3]` is `Γ(2,3,3;1,0,0)` and `⟨1⟩ ⊥ A₂` is `Γ(1,2,2;0,0,1)`.

The hosts of Lemma 3.2 are `I₄ ⊥ [2,1,4]`, `I₃ ⊥ P₄`, `I₄` and `I₅`, with `P₄ = Γ(2,2,4;1,0,1)`.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

/-! ### The tests -/

/-- `I₃`. -/
def testI3 : GramLattice (Fin 3) := ofGram3 1 1 1 0 0 0 (by decide) (by decide) (by decide)

/-- `⟨1⟩ ⊥ A₂`, the unit lift of `A₂ = [2, 1, 2]`. -/
def testI1A2 : GramLattice (Fin 3) := ofGram3 1 2 2 0 0 1 (by decide) (by decide) (by decide)

/-- `⟨1, 3, 3⟩`, the unit lift of `⟨3, 3⟩`. -/
def test133 : GramLattice (Fin 3) := ofGram3 1 3 3 0 0 0 (by decide) (by decide) (by decide)

/-- `⟨1, 2, 3⟩`, the unit lift of `⟨2, 3⟩`. -/
def test123 : GramLattice (Fin 3) := ofGram3 1 2 3 0 0 0 (by decide) (by decide) (by decide)

/-- `⟨3⟩ ⊥ [2, 1, 3]`. -/
def test3_213 : GramLattice (Fin 3) := ofGram3 2 3 3 1 0 0 (by decide) (by decide) (by decide)

/-- `⟨3⟩ ⊥ [3, 1, 3]`. -/
def test3_313 : GramLattice (Fin 3) := ofGram3 3 3 3 0 0 1 (by decide) (by decide) (by decide)

/-- `Γ(3, 3, 4; 1, 1, -1)`. -/
def testG334m : GramLattice (Fin 3) := ofGram3 3 3 4 1 1 (-1) (by decide) (by decide) (by decide)

/-- `⟨1⟩ ⊥ [2, 1, 3]`, the unit lift of `[2, 1, 3]`. -/
def test1_213 : GramLattice (Fin 3) := ofGram3 1 2 3 0 0 1 (by decide) (by decide) (by decide)

/-- `⟨2⟩ ⊥ A₂`. -/
def test2A2 : GramLattice (Fin 3) := ofGram3 2 2 2 1 0 0 (by decide) (by decide) (by decide)

/-- `Γ(2, 3, 3; 0, 1, 1)`. -/
def testG233 : GramLattice (Fin 3) := ofGram3 2 3 3 0 1 1 (by decide) (by decide) (by decide)

/-- `⟨1⟩ ⊥ [2, 1, 4]`, the unit lift of `[2, 1, 4]`. -/
def test1_214 : GramLattice (Fin 3) := ofGram3 1 2 4 0 0 1 (by decide) (by decide) (by decide)

/-- `⟨2, 3, 3⟩`. -/
def test233 : GramLattice (Fin 3) := ofGram3 2 3 3 0 0 0 (by decide) (by decide) (by decide)

/-- `Γ(3, 3, 4; 1, 1, 1)`. -/
def testG334 : GramLattice (Fin 3) := ofGram3 3 3 4 1 1 1 (by decide) (by decide) (by decide)

/-- `Γ(3, 4, 4; 1, 1, 1)`. -/
def testG344 : GramLattice (Fin 3) := ofGram3 3 4 4 1 1 1 (by decide) (by decide) (by decide)

/-! ### The rows -/

/-- Row 1: `I₃`. -/
def testRow3_1 : List (GramLattice (Fin 3)) := [testI3]

/-- Row 2: `⟨1⟩ ⊥ A₂`. -/
def testRow3_2 : List (GramLattice (Fin 3)) := [testI1A2]

/-- Row 3: `⟨1, 3, 3⟩`. -/
def testRow3_3 : List (GramLattice (Fin 3)) := [test133]

/-- Row 4: `⟨1, 2, 3⟩`, `⟨3⟩ ⊥ [2,1,3]`, `⟨3⟩ ⊥ [3,1,3]`, `Γ(3,3,4;1,1,-1)`. -/
def testRow3_4 : List (GramLattice (Fin 3)) := [test123, test3_213, test3_313, testG334m]

/-- Row 5: `⟨1⟩ ⊥ [2,1,3]`, `⟨2⟩ ⊥ A₂`, `Γ(2,3,3;0,1,1)`. -/
def testRow3_5 : List (GramLattice (Fin 3)) := [test1_213, test2A2, testG233]

/-- Row 6: `⟨1⟩ ⊥ [2,1,4]`, `⟨2,3,3⟩`, `Γ(3,3,4;1,1,1)`, `Γ(3,4,4;1,1,1)`. -/
def testRow3_6 : List (GramLattice (Fin 3)) := [test1_214, test233, testG334, testG344]

/-- The six rows of Table 1 (row `i + 1` of the paper is `testRowList3 i`). -/
def testRowList3 : Fin 6 → List (GramLattice (Fin 3)) :=
  ![testRow3_1, testRow3_2, testRow3_3, testRow3_4, testRow3_5, testRow3_6]

/-! ### The hosts -/

/-- `P₄ = Γ(2, 2, 4; 1, 0, 1)`, with Gram matrix `[[2, 1, 0], [1, 2, 1], [0, 1, 4]]`. -/
def latticeP4 : GramLattice (Fin 3) := ofGram3 2 2 4 1 0 1 (by decide) (by decide) (by decide)

/-- `I₄ ⊥ [2, 1, 4]`, the host of row 3 (`t = 4`). -/
def host3 : GramLattice (Fin 6) := orthogonalSumFin (standardLattice 4) bracket214

/-- `I₃ ⊥ P₄`, the host of row 4 (`t = 4`). -/
def host4 : GramLattice (Fin 6) := orthogonalSumFin (standardLattice 3) latticeP4

/-- `I₄`, the host of row 5 (`t = 3`). -/
def host5 : GramLattice (Fin 4) := standardLattice 4

/-- `I₅`, the host of row 6 (`t = 4`). -/
def host6 : GramLattice (Fin 5) := standardLattice 5

end UniversalityCriteria

end KimKimOh
