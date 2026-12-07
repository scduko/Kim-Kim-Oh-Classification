import KimKimOh.Classification.Sufficiency
import KimKimOh.UniversalityCriteria.Criterion2

/-!
# Universality criteria: the theorems

The theorems on universality criteria, without hypotheses.

**The 2-universality criterion.** The eleven quinary lattices of `Classification.list2` are
2-universal (`Classification.isUniversal_list2`: Kim–Kim–Oh, Theorem 1, the classification for
`n = 2`). Hence:

* `criterion2 : Criterion2Statement` — a set of binary lattices is a
  2-criterion set if and only if it contains the six tests `I₂`, `A₂`, `⟨3, 3⟩`, `⟨2, 3⟩`,
  `[2, 1, 3]`, `[2, 1, 4]` of Kim, Kim and Oh; these are pairwise non-isometric, so they form the
  unique minimal 2-criterion (Kim–Kim–Oh, Theorem 2; Kominers, Note Mat. 28 (2008)).

**The criteria for 3-universality** (*Minimal criteria for 3-universality*). The eleven senary
lattices of `Classification.list3` are 3-universal (`Classification.isUniversal_list3`: Kim–Kim–Oh,
Proposition 3, with the two starred lattices by Theorem 1.2 of the companion paper). Hence:

* `minimalCriteria3 : MinimalCriteria3Statement` — Theorem 1.1: a set of ternary
  lattices is a 3-criterion set if and only if it meets each of the six rows of Table 1, and the
  minimal criteria are the 48 selections of one lattice from each row;
* `exceptionalSets3 : ExceptionalSets3Statement` — Corollary 5.1: the minimal nonempty
  3-exceptional sets are the six rows;
* `isUniversal_3_iff_lift`, `unitLifts_criterion` — Proposition 2.2 and the criterion of the
  six unit lifts.

This module needs the build of the classification (`KimKimOh.Classification.Sufficiency`, with
the kernel checks of Theorem 1.2); the modules up to `UniversalityCriteria/Criterion2.lean` do not.
-/

namespace KimKimOh

open GramLattice

namespace UniversalityCriteria

/-! ### The 2-universality criterion -/

/-- **The 2-universality criterion** (Kim–Kim–Oh, Theorem 2, and its uniqueness): a set of binary
lattices is a 2-criterion set if and only if it contains `I₂`, `A₂`, `⟨3, 3⟩`, `⟨2, 3⟩`,
`[2, 1, 3]` and `[2, 1, 4]`. -/
theorem criterion2 : Criterion2Statement :=
  criterion2_of Classification.isUniversal_list2

/-- **Kim–Kim–Oh, Theorem 2.** A lattice representing the six binary test lattices is
2-universal. -/
theorem criterion2_sufficiency {r : ℕ} (L : GramLattice (Fin r))
    (h : ∀ i, L.Represents (testLattices2 i)) : L.IsUniversal 2 :=
  (criterion2.criterion_iff (Set.range fun i => IsometryClass.of (testLattices2 i))).mpr
    (fun i => ⟨i, rfl⟩) r L fun c ⟨i, hi⟩ => by subst hi; exact h i

/-! ### The criteria for 3-universality -/

/-- **The minimal criteria for 3-universality** (Theorem 1.1 of *Minimal criteria for
3-universality*). -/
theorem minimalCriteria3 : MinimalCriteria3Statement :=
  minimalCriteria3_of Classification.isUniversal_list3

/-- **The minimal 3-exceptional sets** (Corollary 5.1 of *Minimal criteria for
3-universality*). -/
theorem exceptionalSets3 : ExceptionalSets3Statement :=
  exceptionalSets3_of Classification.isUniversal_list3

/-- **Proposition 2.2.** A lattice is 3-universal if and only if it is `⟨1⟩ ⊥ M` with `M`
2-universal. -/
theorem isUniversal_3_iff_lift {r : ℕ} (L : GramLattice (Fin r)) : L.IsUniversal 3 ↔
    ∃ (m : ℕ) (M : GramLattice (Fin m)), M.IsUniversal 2 ∧
      L.Isometric ((standardLattice 1).orthogonalSum M) :=
  isUniversal_3_iff Classification.isUniversal_list3 L

/-- The six unit lifts of the binary criterion form a 3-criterion (§2). -/
theorem unitLifts_criterion :
    IsCriterionSet 3 {IsometryClass.of testI3, IsometryClass.of testI1A2, IsometryClass.of test133,
    IsometryClass.of test123, IsometryClass.of test1_213, IsometryClass.of test1_214} :=
  unitLifts_isCriterion Classification.isUniversal_list3

end UniversalityCriteria

end KimKimOh
