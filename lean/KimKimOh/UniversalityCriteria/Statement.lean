import KimKimOh.UniversalityCriteria.Tests
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal

/-!
# Statement of *Minimal criteria for 3-universality*

The notions are those of the paper, for every `n`; the isometry classes `IsometryClass n` and
`RepresentsClass` are shared with the classification (`KimKimOh/GramLattice/Isometry.lean`).

* `IsCriterionSet n C`: every lattice, of any finite rank, representing all the classes of `C`
  is `n`-universal (an `n`-criterion set); `IsCompulsory n c`: `c` lies in every `n`-criterion
  set.
* `exceptionalSet n L`: the set `Eₙ(L)` of the classes of rank `n` not represented by `L`;
  `IsExceptionalSet n E`: `E` is `Eₙ(L)` for some `L`.
* `testRow3 i`: row `i + 1` of Table 1, as a set of classes of ternary lattices;
  `IsTestSelection3 S`: `S` consists of one class from each row.
* `testLattices2`: the six binary test lattices of Kim, Kim and Oh, the first column of Table 1.

`Criterion2Statement` is the 2-universality criterion quoted in the introduction: a lattice
representing the six binary test lattices is 2-universal (Kim–Kim–Oh, Theorem 2), and every
2-criterion set contains them (Kominers, Note Mat. 28 (2008), Theorem 2). It is proved in
`UniversalityCriteria/Criterion2.lean` from the 2-universality of the eleven lattices of
`Classification.list2`.

`MinimalCriteria3Statement` is Theorem 1.1 and `ExceptionalSets3Statement` is Corollary 4.1, for
arbitrary (possibly infinite) sets of tests. They are proved in `UniversalityCriteria/Main.lean`
from the 3-universality of the eleven lattices of `Classification.list3`. The finiteness theorem
of Kim, Kim and Oh, which the paper uses to pass from finite criteria to arbitrary ones, is not
needed: `UniversalityCriteria/Universal.lean` constructs, for each row, a lattice whose exceptions
are exactly the row.

The three statements are proved without hypotheses in `UniversalityCriteria/Theorems.lean`.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

/-! ### Criteria and exceptional sets, for every `n` -/

/-- A set of classes of lattices of rank `n` is an **`n`-criterion set**: every lattice
representing all of them is `n`-universal. A lattice of rank `r` is given by a Gram matrix
indexed by `Fin r`. -/
def IsCriterionSet (n : ℕ) (C : Set (IsometryClass n)) : Prop :=
  ∀ (r : ℕ) (L : GramLattice (Fin r)), (∀ c ∈ C, RepresentsClass L c) → L.IsUniversal n

/-- `c` is **compulsory** for testing `n`-universality: it lies in every `n`-criterion set. -/
def IsCompulsory (n : ℕ) (c : IsometryClass n) : Prop :=
  ∀ C : Set (IsometryClass n), IsCriterionSet n C → c ∈ C

/-- `Eₙ(L)`: the classes of lattices of rank `n` not represented by `L`. -/
def exceptionalSet (n : ℕ) {ι : Type*} [Fintype ι] (L : GramLattice ι) : Set (IsometryClass n) :=
  {c | ¬ RepresentsClass L c}

/-- `E` is an `n`-exceptional set: `E = Eₙ(L)` for some lattice `L`. -/
def IsExceptionalSet (n : ℕ) (E : Set (IsometryClass n)) : Prop :=
  ∃ (r : ℕ) (L : GramLattice (Fin r)), exceptionalSet n L = E

/-! ### The criteria for 3-universality -/

/-- Row `i + 1` of Table 1, as a set of classes of ternary lattices. -/
def testRow3 (i : Fin 6) : Set (IsometryClass 3) := {c | ∃ M ∈ testRowList3 i, c = .of M}

/-- `S` consists of one class from each row of Table 1. -/
def IsTestSelection3 (S : Set (IsometryClass 3)) : Prop :=
  ∃ f : Fin 6 → IsometryClass 3, (∀ i, f i ∈ testRow3 i) ∧ S = Set.range f

/-- **Theorem 1.1.** A set of ternary lattices is a 3-criterion set if and only if it meets each
of the six rows; the rows are pairwise disjoint; the compulsory test lattices are exactly `I₃`,
`⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩`; the minimal criteria are exactly the 48 sets obtained by choosing one
lattice from each row. -/
structure MinimalCriteria3Statement : Prop where
  /-- A set of classes is a criterion if and only if it meets every row. -/
  criterion_iff : ∀ C : Set (IsometryClass 3), IsCriterionSet 3 C ↔ ∀ i, (C ∩ testRow3 i).Nonempty
  /-- The rows are pairwise disjoint. -/
  disjoint : ∀ i j : Fin 6, i ≠ j → Disjoint (testRow3 i) (testRow3 j)
  /-- The compulsory classes are `I₃`, `⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩`. -/
  compulsory_iff : ∀ c : IsometryClass 3,
    IsCompulsory 3 c ↔ c = .of testI3 ∨ c = .of testI1A2 ∨ c = .of test133
  /-- The minimal criteria are the selections of one class from each row. -/
  minimal_iff : ∀ S : Set (IsometryClass 3), Minimal (IsCriterionSet 3) S ↔ IsTestSelection3 S
  /-- There are exactly 48 selections. -/
  card : {S : Set (IsometryClass 3) | IsTestSelection3 S}.ncard = 48

/-- **Corollary 4.1.** The inclusion-minimal nonempty 3-exceptional sets are exactly the six
rows: every nonempty 3-exceptional set contains a row, and each row is 3-exceptional. The ternary
lattices that are the sole exception of a lattice are `I₃`, `⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩`. -/
structure ExceptionalSets3Statement : Prop where
  /-- The exceptional set of a lattice that is not 3-universal contains a row. -/
  row_subset : ∀ (r : ℕ) (L : GramLattice (Fin r)), ¬ L.IsUniversal 3 →
    ∃ i, testRow3 i ⊆ exceptionalSet 3 L
  /-- Each row is an exceptional set. -/
  row_exceptional : ∀ i, IsExceptionalSet 3 (testRow3 i)
  /-- The inclusion-minimal nonempty exceptional sets are the rows. -/
  minimal_iff : ∀ E : Set (IsometryClass 3),
    Minimal (fun E => IsExceptionalSet 3 E ∧ E.Nonempty) E ↔ ∃ i, E = testRow3 i
  /-- The sole exceptions are `I₃`, `⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩`. -/
  sole_iff : ∀ c : IsometryClass 3,
    IsExceptionalSet 3 {c} ↔ c = .of testI3 ∨ c = .of testI1A2 ∨ c = .of test133

/-! ### The 2-universality criterion -/

/-- The six binary test lattices of Kim, Kim and Oh: `I₂`, `A₂`, `⟨3, 3⟩`, `⟨2, 3⟩`,
`[2, 1, 3]`, `[2, 1, 4]` (the first column of Table 1). -/
def testLattices2 : Fin 6 → GramLattice (Fin 2) :=
  ![standardLattice 2, rootA2, diagonal33, diagonal23, bracket213, bracket214]

/-- **The 2-universality criterion.** A set of binary lattices is a 2-criterion set if and only if
it contains the six test lattices (Kim–Kim–Oh, Theorem 2, and Kominers, Theorem 2); the six are
pairwise non-isometric; so they form the only minimal 2-criterion set. -/
structure Criterion2Statement : Prop where
  /-- A set of classes is a 2-criterion set if and only if it contains the six test lattices. -/
  criterion_iff : ∀ C : Set (IsometryClass 2),
    IsCriterionSet 2 C ↔ ∀ i, IsometryClass.of (testLattices2 i) ∈ C
  /-- The six test lattices are distinct classes. -/
  injective : Function.Injective fun i => IsometryClass.of (testLattices2 i)
  /-- The six test lattices form the only minimal 2-criterion set. -/
  minimal_iff : ∀ S : Set (IsometryClass 2),
    Minimal (IsCriterionSet 2) S ↔ S = Set.range fun i => IsometryClass.of (testLattices2 i)

end UniversalityCriteria

end KimKimOh
