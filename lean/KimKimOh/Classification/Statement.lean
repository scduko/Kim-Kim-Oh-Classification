import KimKimOh.Classification.LatticesE

/-!
# The classification of `n`-universal lattices of minimal rank, `2 ≤ n ≤ 8`

Kim–Kim–Oh (1999) for `n ≤ 5`, with the three starred cases settled by Theorem 1.2 of the paper,
and Oh (2000) for `6 ≤ n ≤ 8`.

`ClassificationStatement n u list`: no lattice of rank less than `u` is `n`-universal, and a
lattice of rank `u` is `n`-universal exactly when it is isometric to one on `list`. A lattice of
rank `r` is given by a Gram matrix indexed by `Fin r`; every lattice is isometric to one of
these (`isometric_reindex`).

| `n` | `u_ℤ(n)` | the list |
| --- | --- | --- |
| 2 | 5 | `list2`, the eleven lattices below |
| 3 | 6 | `list3`: `⟨1⟩ ⊥ N` for the eleven `N` of `list2` |
| 4 | 7 | `list4`: `I₇`, `I₆⊥A₁`, `I₅⊥A₂` |
| 5 | 8 | `list5`: `I₈`, `I₇⊥A₁` |
| 6 | 13 | `list6`: `E₆⊥I₇`, `E₇⊥I₆` |
| 7 | 15 | `list7`: `E₈⊥I₇`, `E₇⊥I₈`, `E₇6[1½]⊥I₇` |
| 8 | 16 | `list8`: `E₈⊥I₈` |

The eleven lattices of `list2` are `I₅`, `⟨1,1,1,1,2⟩`, `⟨1,1,1,1,3⟩`, `⟨1,1,1,2,2⟩`,
`⟨1,1,1,2,3⟩`, `I₃⊥A₂`, `I₃⊥[2,1,3]`, `⟨1,1,2⟩⊥A₂`, `⟨1,1,3⟩⊥A₂`, `I₂⊥[2,1,2,1,2]` and
`I₂⊥[2,1,2,1,3]`. No two entries of a list are isometric (`Classification/Distinct.lean`).

`ClassificationLe8Statement` is the conjunction for `2 ≤ n ≤ 8`. The lists and the statements are
in the namespace `KimKimOh.Classification`, with the classification's theorems.
-/

namespace KimKimOh.Classification

open GramLattice

/-- The eleven 2-universal quinary lattices (KKO, Theorem 1). -/
def list2 : List (GramLattice (Fin 5)) :=
  [standardLattice 5, diagonalLatticeFin ![1, 1, 1, 1, 2], diagonalLatticeFin ![1, 1, 1, 1, 3],
    diagonalLatticeFin ![1, 1, 1, 2, 2],
    diagonalLatticeFin ![1, 1, 1, 2, 3], orthogonalSumFin (standardLattice 3) rootA2,
    orthogonalSumFin (standardLattice 3) bracket213,
    orthogonalSumFin (diagonalLatticeFin ![1, 1, 2]) rootA2,
        orthogonalSumFin (diagonalLatticeFin ![1, 1, 3]) rootA2,
    orthogonalSumFin (standardLattice 2) bracket21212,
        orthogonalSumFin (standardLattice 2) bracket21213]

/-- The eleven 3-universal senary lattices: `⟨1⟩ ⊥ N` for `N` in `list2` (KKO, Proposition 3,
with the two starred lattices by Theorem 1.2). -/
def list3 : List (GramLattice (Fin 6)) :=
  list2.map (orthogonalSumFin (standardLattice 1))

/-- The three 4-universal lattices of rank 7. -/
def list4 : List (GramLattice (Fin 7)) :=
  [standardLattice 7, orthogonalSumFin (standardLattice 6) rootA1,
      orthogonalSumFin (standardLattice 5) rootA2]

/-- The two 5-universal lattices of rank 8 (the third candidate, `I₆ ⊥ A₂`, is not
5-universal by Theorem 1.2). -/
def list5 : List (GramLattice (Fin 8)) :=
  [standardLattice 8, orthogonalSumFin (standardLattice 7) rootA1]

/-- The two 6-universal lattices of rank 13 (Oh, §2). -/
def list6 : List (GramLattice (Fin 13)) :=
  [orthogonalSumFin rootE6 (standardLattice 7), orthogonalSumFin rootE7 (standardLattice 6)]

/-- The three 7-universal lattices of rank 15 (Oh, Theorem 3.3). -/
def list7 : List (GramLattice (Fin 15)) :=
  [orthogonalSumFin rootE8 (standardLattice 7), orthogonalSumFin rootE7 (standardLattice 8),
    orthogonalSumFin gluedE7 (standardLattice 7)]

/-- The 8-universal lattice of rank 16 (Oh, Theorem 3.1). -/
def list8 : List (GramLattice (Fin 16)) :=
  [orthogonalSumFin rootE8 (standardLattice 8)]

/-- No lattice of rank less than `u` is `n`-universal, and a lattice of rank `u` is
`n`-universal exactly when it is isometric to one on `list`. -/
def ClassificationStatement (n u : ℕ) (list : List (GramLattice (Fin u))) : Prop :=
  (∀ r < u, ∀ L : GramLattice (Fin r), ¬ L.IsUniversal n) ∧
    ∀ L : GramLattice (Fin u), L.IsUniversal n ↔ ∃ M ∈ list, L.Isometric M

/-- **The classification of `n`-universal lattices of minimal rank for `2 ≤ n ≤ 8`.** -/
def ClassificationLe8Statement : Prop :=
  ClassificationStatement 2 5 list2 ∧ ClassificationStatement 3 6 list3 ∧
    ClassificationStatement 4 7 list4 ∧ ClassificationStatement 5 8 list5 ∧
    ClassificationStatement 6 13 list6 ∧ ClassificationStatement 7 15 list7 ∧
    ClassificationStatement 8 16 list8

end KimKimOh.Classification
