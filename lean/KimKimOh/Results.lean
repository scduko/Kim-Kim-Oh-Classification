import KimKimOh.Main
import KimKimOh.Classification.Main
import KimKimOh.UniversalityCriteria.Theorems

/-!
# The results of the library, by paper

Each headline theorem formalized here, restated under its source numbering.
The development itself uses descriptive names (`docs/NAMING.md`, rule 8); every statement below
is proved by the theorem it cites, without hypotheses. Where Kim, Kim and Oh left a case open,
the statement is the one completed by Theorem 1.2 of *Completing the Kim–Kim–Oh
classification*, and its docstring says so.

* `Completion`: *Completing the Kim–Kim–Oh classification of minimal-rank n-universal lattices
  for 2 ≤ n ≤ 8* (Theorems 1.1 and 1.2).
* `MinimalCriteria`: *Minimal criteria for 3-universality* (Theorem 1.1, Corollary 5.1).
* `KKO1999`: B. M. Kim, M.-H. Kim and B.-K. Oh, *2-universal positive definite integral quinary
  quadratic forms*, Contemp. Math. 249 (1999), 51–62 (Theorems 1 and 2, Proposition 3).
* `Kominers2008`: S. D. Kominers, *Uniqueness of the 2-universality criterion*, Note Mat. 28
  (2008) (Theorem 2).
* `Oh2000`: B.-K. Oh, *Universal ℤ-lattices of minimal rank*, Proc. Amer. Math. Soc. 128 (2000)
  (Theorems 2.3, 2.5, 3.1, 3.3, Corollary 3.2).
* `KimOh1997`: M.-H. Kim and B.-K. Oh, *Representations of positive definite senary integral
  quadratic forms by a sum of squares*, J. Number Theory 63 (1997) (Proposition 3.1).
-/

namespace KimKimOh

open GramLattice Classification UniversalityCriteria

namespace Completion

/-- **Theorem 1.1**, with the three starred cases settled by Theorem 1.2: the `n`-universal
lattices of minimal rank `u_ℤ(n)` for `2 ≤ n ≤ 8`. -/
theorem theorem_1_1 : ClassificationLe8Statement := classification_le_8

/-- **Theorem 1.2.** `I₃ ⊥ A₁ ⊥ A₂` and `I₃ ⊥ A₂ ⊥ ⟨3⟩` are 3-universal; `I₆ ⊥ A₂` is not
5-universal. -/
theorem theorem_1_2 : StarredCasesStatement := starredCases

end Completion

namespace MinimalCriteria

/-- **Theorem 1.1.** The 3-criterion sets, the compulsory test lattices and the 48 minimal
criteria. -/
theorem theorem_1_1 : MinimalCriteria3Statement := minimalCriteria3

/-- **Corollary 5.1.** The minimal nonempty 3-exceptional sets.
The declaration name retains the earlier numbering for compatibility. -/
theorem corollary_4_1 : ExceptionalSets3Statement := exceptionalSets3

end MinimalCriteria

namespace KKO1999

/-- **Theorem 1.** The 2-universal quinary lattices are, up to isometry, the eleven lattices of
`list2`. The statement also says that no lattice of rank less than 5 is 2-universal. -/
theorem theorem_1 : ClassificationStatement 2 5 list2 := classification_2

/-- **Theorem 2.** A lattice representing the six binary test lattices is 2-universal. -/
theorem theorem_2 {r : ℕ} (L : GramLattice (Fin r)) (h : ∀ i, L.Represents (testLattices2 i)) :
    L.IsUniversal 2 :=
  criterion2_sufficiency L h

/-- **Proposition 3, `n = 3`**, completed by Theorem 1.2 of *Completing the Kim–Kim–Oh
classification*: the eleven 3-universal lattices of rank 6. Kim, Kim and Oh left open whether the
starred lattices `I₃ ⊥ A₁ ⊥ A₂` and `I₃ ⊥ A₂ ⊥ ⟨3⟩` are 3-universal; Theorem 1.2(i)–(ii) proves
that they are, so both are on `list3`. -/
theorem proposition_3_n3 : ClassificationStatement 3 6 list3 := classification_3

/-- **Proposition 3, `n = 4`**: `I₇`, `I₆ ⊥ A₁` and `I₅ ⊥ A₂` are the 4-universal lattices of
rank 7. -/
theorem proposition_3_n4 : ClassificationStatement 4 7 list4 := classification_4

/-- **Proposition 3, `n = 5`**, completed by Theorem 1.2 of *Completing the Kim–Kim–Oh
classification*: `I₈` and `I₇ ⊥ A₁` are the 5-universal lattices of rank 8. Kim, Kim and Oh left
open whether the starred lattice `I₆ ⊥ A₂` is 5-universal; Theorem 1.2(iii) proves that it is
not, so it is not on `list5`. -/
theorem proposition_3_n5 : ClassificationStatement 5 8 list5 := classification_5

/-- **Proposition 3**, for `n = 3, 4, 5` together, completed by Theorem 1.2 of *Completing the
Kim–Kim–Oh classification* (`proposition_3_n3`, `proposition_3_n4`, `proposition_3_n5`). -/
theorem proposition_3 :
    ClassificationStatement 3 6 list3 ∧ ClassificationStatement 4 7 list4 ∧
      ClassificationStatement 5 8 list5 :=
  ⟨proposition_3_n3, proposition_3_n4, proposition_3_n5⟩

end KKO1999

namespace Kominers2008

/-- **Theorem 2.** The six binary test lattices form the unique minimal 2-criterion set. -/
theorem theorem_2 : Criterion2Statement := criterion2

end Kominers2008

namespace Oh2000

/-! The classification for `n = 6`, that `E₆ ⊥ I₇` and `E₇ ⊥ I₆` are the 6-universal lattices of
rank 13 and that none has smaller rank, assembles §2 (`Classification.classification_6`, part of
`Completion.theorem_1_1`); the numbered results are the two universality theorems. -/

/-- **Theorem 2.3.** `E₇ ⊥ I₆` is 6-universal. -/
theorem theorem_2_3 : (orthogonalSumFin rootE7 (standardLattice 6)).IsUniversal 6 :=
  Sufficiency6.isUniversal_E7I6

/-- **Theorem 2.5.** `E₆ ⊥ I₇` is 6-universal. -/
theorem theorem_2_5 : (orthogonalSumFin rootE6 (standardLattice 7)).IsUniversal 6 :=
  Sufficiency6.isUniversal_E6I7

/-- **Corollary 3.2.** `E₈ ⊥ I₇` is 7-universal. -/
theorem corollary_3_2 : (orthogonalSumFin rootE8 (standardLattice 7)).IsUniversal 7 :=
  Sufficiency8.isUniversal_E8I7

/-- **Theorem 3.3.** The 7-universal lattices of rank 15. -/
theorem theorem_3_3 : ClassificationStatement 7 15 list7 := classification_7

/-- **Theorem 3.1.** `E₈ ⊥ I₈` is the only 8-universal lattice of rank 16. -/
theorem theorem_3_1 : ClassificationStatement 8 16 list8 := classification_8

end Oh2000

namespace KimOh1997

/-- **Proposition 3.1.** `I₉` represents every senary lattice of even determinant. -/
theorem proposition_3_1 :
    ∀ ℓ : GramLattice (Fin 6), 2 ∣ ℓ.gram.det → (standardLattice 9).Represents ℓ :=
  KimOh9.kimOh9

end KimOh1997

end KimKimOh
