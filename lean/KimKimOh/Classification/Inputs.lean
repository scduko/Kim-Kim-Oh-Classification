import KimKimOh.Classification.Statement
import KimKimOh.Hosts
import KimKimOh.Maximal

/-!
# Local–global principle and local universality

The local–global principle and local universality, the two properties from which the lattices of
class number 1 on the lists are proved universal.

* `LocalGlobal n L`: every lattice of rank at most `n` represented by `L` over every `ℤ_p` is
  represented by `L`. For a lattice of class number 1 this is the genus representation theorem.
* `LocallyUniversal n L`: `L` represents every lattice of rank at most `n` over every `ℤ_p`.

For `n ≤ 5` the lattices of class number 1 are proved universal from these two properties
(`cno2_isUniversal`, `cno3_isUniversal`, `List4`, `List5.I8`). The two properties are general; the
sublists `Classification.classNumberOne2`, `Classification.classNumberOne3base` and
`Classification.classNumberOne3` of the lists name the lattices of class number 1.
-/

namespace KimKimOh

open GramLattice

/-- `L` represents every lattice of rank at most `n` that it represents over every `ℤ_p`. -/
def LocalGlobal {ι : Type*} [Fintype ι] (n : ℕ) (L : GramLattice ι) : Prop :=
  ∀ ⦃m : ℕ⦄, m ≤ n → ∀ T : GramLattice (Fin m),
    (∀ p : ℕ, p.Prime → LocallyRepresents L.gram T.gram p) → L.Represents T

/-- `L` represents every lattice of rank at most `n` over every `ℤ_p`. -/
def LocallyUniversal {ι : Type*} [Fintype ι] (n : ℕ) (L : GramLattice ι) : Prop :=
  ∀ ⦃m : ℕ⦄, m ≤ n → ∀ T : GramLattice (Fin m), ∀ p : ℕ, p.Prime → LocallyRepresents L.gram T.gram p

theorem isUniversal_of_local {ι : Type*} [Fintype ι] {n : ℕ} {L : GramLattice ι}
    (h1 : LocalGlobal n L) (h2 : LocallyUniversal n L) : L.IsUniversal n :=
  fun _ hm T => h1 hm T fun p hp => h2 hm T p hp

namespace Classification

/-- Nine lattices of `list2` of class number 1: all but `⟨1,1,2⟩ ⊥ A₂` (class number 2) and
`⟨1,1,3⟩ ⊥ A₂`, which are proved 2-universal (`kko112_universal`, `kko113_universal`). -/
def classNumberOne2 : List (GramLattice (Fin 5)) :=
  [standardLattice 5, diagonalLatticeFin ![1, 1, 1, 1, 2], diagonalLatticeFin ![1, 1, 1, 1, 3],
    diagonalLatticeFin ![1, 1, 1, 2, 2],
    diagonalLatticeFin ![1, 1, 1, 2, 3], orthogonalSumFin (standardLattice 3) rootA2,
    orthogonalSumFin (standardLattice 3) bracket213,
    orthogonalSumFin (standardLattice 2) bracket21212,
        orthogonalSumFin (standardLattice 2) bracket21213]

/-- The eight lattices `N` of `list2` with `⟨1⟩ ⊥ N` of class number 1: all but
`⟨1,1,1,2,3⟩` (`⟨1⟩ ⊥ N = I₄ ⊥ A₁ ⊥ ⟨3⟩` has class number 2) and the two lattices with
`⟨1⟩ ⊥ N` starred. -/
def classNumberOne3base : List (GramLattice (Fin 5)) :=
  [standardLattice 5, diagonalLatticeFin ![1, 1, 1, 1, 2], diagonalLatticeFin ![1, 1, 1, 1, 3],
    diagonalLatticeFin ![1, 1, 1, 2, 2],
    orthogonalSumFin (standardLattice 3) rootA2, orthogonalSumFin (standardLattice 3) bracket213,
    orthogonalSumFin (standardLattice 2) bracket21212,
    orthogonalSumFin (standardLattice 2) bracket21213]

/-- The eight lattices of `list3` of class number 1. -/
def classNumberOne3 : List (GramLattice (Fin 6)) :=
  classNumberOne3base.map (orthogonalSumFin (standardLattice 1))

end Classification

end KimKimOh
