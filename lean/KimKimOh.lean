import KimKimOh.Main
import KimKimOh.AxiomAudit
import KimKimOh.Classification.Main
import KimKimOh.UniversalityCriteria.Theorems
import KimKimOh.Results

/-!
# Minimal-rank universal lattices

A Lean formalization of results on positive-definite integral lattices. `KimKimOh/Results.lean`
restates each headline theorem under its number in the paper that proves it.

**Theorem 1.2** of the manuscript *Completing the Kim–Kim–Oh classification of minimal-rank
`n`-universal lattices for `2 ≤ n ≤ 8`*:

1. `I₃ ⊥ A₁ ⊥ A₂` is 3-universal;
2. `I₃ ⊥ A₂ ⊥ ⟨3⟩` is 3-universal;
3. `I₆ ⊥ A₂` is not 5-universal.

The statement is `KimKimOh.Classification.StarredCasesStatement` (`KimKimOh/Statement.lean`), and
`KimKimOh.Classification.starredCases` (`KimKimOh/Main.lean`) proves it without hypotheses; the
names of the first release, `KimKimOh.MainTheorem` and `KimKimOh.mainTheorem`, remain as
deprecated aliases. Two classical results come from Jonathan Hanke's QuadFormsKB (vendored in
`QuadFormsKB/`): the genus representation theorem and the Conway–Sloane mass formula. From them,
the local–global principle for `K₃` and `K₉` (`KimKimOh/Bridge/LocalGlobal.lean`) and the
2-universality of `⟨1, 1, 3⟩ ⊥ A₂` and `⟨1, 1, 2⟩ ⊥ A₂` (Kim–Kim–Oh, Theorem 1;
`KimKimOh/Genus/Kko113.lean`, `KimKimOh/Genus/Kko112.lean`) are proved. Part 3 has a short proof
of its own (`not_isUniversal_I6A2`).

**The classification for `2 ≤ n ≤ 8`** (Kim–Kim–Oh 1999 for `n ≤ 5`, with the three starred cases
settled by Theorem 1.2, and Oh 2000 for `6 ≤ n ≤ 8`): `KimKimOh.Classification.classification_le_8`
(`KimKimOh/Classification/Main.lean`). For each `n`, no lattice of rank less than `u_ℤ(n)` is
`n`-universal, and a lattice of rank `u_ℤ(n)` is `n`-universal exactly when it is isometric to one
on the list (`KimKimOh.Classification.ClassificationStatement`,
`KimKimOh/Classification/Statement.lean`); `KimKimOh.Classification.classification_count` counts the
classes: 11, 11, 3, 2, 2, 3 and 1. The classification's statements, lists and theorems are in the
namespace `KimKimOh.Classification`, and those of the criteria in `KimKimOh.UniversalityCriteria`.

**Universality criteria** (`KimKimOh/UniversalityCriteria/Theorems.lean`, namespace
`KimKimOh.UniversalityCriteria`): the six binary test lattices of Kim, Kim and Oh form the unique
minimal 2-criterion set (`criterion2`), and, from the manuscript *Minimal criteria for
3-universality*, the minimal 3-criterion sets are the 48 selections of one lattice from each row
of its Table 1, the compulsory test lattices are `I₃`, `⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩`
(`minimalCriteria3`), and the minimal nonempty 3-exceptional sets are the rows
(`exceptionalSets3`).

The names follow the conventions of `docs/NAMING.md`.
-/
