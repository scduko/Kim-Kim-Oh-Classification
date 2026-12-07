# Universality criteria: the Lean formalization

Lean 4 / Mathlib formalization of two results on criterion sets for universal lattices:

1. **The 2-universality criterion.** A positive-definite integral lattice is 2-universal as soon
   as it represents the six binary lattices `I₂`, `A₂`, `⟨3, 3⟩`, `⟨2, 3⟩`, `[2, 1, 3]`,
   `[2, 1, 4]` (Kim, Kim and Oh, *2-universal positive definite integral quinary quadratic forms*,
   Contemp. Math. 249 (1999), Theorem 2), and every 2-criterion set contains these six (Kominers,
   *Uniqueness of the 2-universality criterion*, Note Mat. 28 (2008)).
2. **The 3-universality criteria.** The preprint [*Minimal Criteria for* # Universality criteria: the Lean formalization

Lean 4 / Mathlib formalization of two results on criterion sets for universal lattices:

1. **The 2-universality criterion.** A positive-definite integral lattice is 2-universal as soon
   as it represents the six binary lattices `I₂`, `A₂`, `⟨3, 3⟩`, `⟨2, 3⟩`, `[2, 1, 3]`,
   `[2, 1, 4]` (Kim, Kim and Oh, *2-universal positive definite integral quinary quadratic forms*,
   Contemp. Math. 249 (1999), Theorem 2), and every 2-criterion set contains these six (Kominers,
   *Uniqueness of the 2-universality criterion*, Note Mat. 28 (2008)).
2. **The 3-universality criteria.** 3`$*-Universality*](https://hexagonmath.org/2612.00625v1) (Scott
   Duke Kominers) and its computational supplement ([`python/universality_criteria/`](../../python/universality_criteria/README.md):
   the checker [`verify_ternary_criteria.py`](../../python/universality_criteria/verify_ternary_criteria.py)
   and its reference outputs
   [`criteria_verification.txt`](../../python/universality_criteria/expected_output/criteria_verification.txt)
   and [`Ternary_criteria_48.csv`](../../python/universality_criteria/expected_output/Ternary_criteria_48.csv)
   in `expected_output/`): a set of ternary lattices is a 3-criterion set if and only if it
   contains three compulsory lattices and meets each of three sets `𝒜`, `ℬ`, `𝒞` of four, three
   and four lattices, so there are exactly 48 minimal criteria, each of size six. The numbering
   below is that of the draft of November 23, 2026.

The modules are in `KimKimOh/UniversalityCriteria/` (namespace `KimKimOh.UniversalityCriteria`).
They build on the lattices, the unit splitting and the kernel searches of the classification
(`KimKimOh/Classification/`). The theorems without hypotheses are together in `Theorems.lean`.

## Results

A set of test lattices is a set of isometry classes, finite or not: `IsometryClass n` is the
quotient of the Gram lattices of rank `n` by isometry, shared with the classification
(`KimKimOh/GramLattice/Isometry.lean`), and `RepresentsClass L c` says that `L` represents the
class `c`. `IsCriterionSet n C` says that every lattice, given by a Gram matrix indexed by `Fin r`
for any `r`, that represents all classes of `C` is `n`-universal; `IsCompulsory n c` says that `c`
lies in every `n`-criterion set; `exceptionalSet n L` is the set `Eₙ(L)` of classes of rank `n`
that `L` does not represent, and `IsExceptionalSet n E` says that `E` is one. The statements use
`n = 2` and `n = 3`.

| Statement | Lean (`Theorems.lean`) |
| --- | --- |
| The 2-universality criterion | `criterion2 : Criterion2Statement` |
| Kim–Kim–Oh, Theorem 2: a lattice representing the six binary test lattices is 2-universal | `criterion2_sufficiency` |
| Theorem 1.1 of *Minimal criteria for 3-universality*, including the compulsory test lattices | `minimalCriteria3 : MinimalCriteria3Statement` |
| Corollary 5.1 | `exceptionalSets3 : ExceptionalSets3Statement` |
| Lemma 2.1 | `represents_list2_of_tests` (`Criterion2.lean`) |
| Proposition 2.2 | `isUniversal_3_iff_lift`, `represents_list3_of_isUniversal` (`Main.lean`) |
| §2: the six unit lifts form a 3-criterion set | `unitLifts_criterion` |

These statements have no hypotheses. Everything depends only on `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no `native_decide`.

**Interface with the classification.** `Theorems.lean` uses exactly two results of
`KimKimOh/Classification/Sufficiency.lean`, in the namespace `KimKimOh.Classification`:

* `Classification.isUniversal_list2 : ∀ M ∈ Classification.list2, M.IsUniversal 2` — the eleven
  quinary lattices (Kim–Kim–Oh, Theorem 1), for the 2-universality criterion;
* `Classification.isUniversal_list3 : ∀ M ∈ Classification.list3, M.IsUniversal 3` — the eleven
  senary lattices (Kim–Kim–Oh, Proposition 3, with the two starred lattices by Theorem 1.2 and
  `I₄ ⊥ A₁ ⊥ ⟨3⟩` by Kim–Oh's theorem on `I₉`), for the criteria for 3-universality.

Every other module takes them as hypotheses (`criterion2_of`,
`minimalCriteria3_of`, `exceptionalSets3_of`), so the modules up to `Criterion2.lean` build
in a few minutes, and `Theorems.lean` needs the build of the classification. The two necessity
statements (a criterion contains the six binary tests; a criterion meets every row) use neither.

## The 2-universality criterion

`Criterion2Statement` (`Statement.lean`), with `testLattices2` the six binary tests:

| Statement | Lean |
| --- | --- |
| A set of binary lattices is a 2-criterion set if and only if it contains the six tests | `Criterion2Statement.criterion_iff` |
| The six tests are pairwise non-isometric | `Criterion2Statement.injective` |
| The six tests form the only minimal 2-criterion set | `Criterion2Statement.minimal_iff` |

The proof is in `Criterion2.lean`.

* **Sufficiency** draws on the classification for `n = 2`. A lattice `L` representing the six tests
  contains one of the eleven 2-universal quinary lattices (`represents_list2_of_tests`), and these
  are 2-universal (`Classification.isUniversal_list2`). The quinary sublattice is found through §4
  of the 3-universality paper: `⟨1⟩ ⊥ L` represents the six unit lifts, hence contains `⟨1⟩ ⊥ N`
  with `N` on the quinary list (`represents_list3_of_rows`), and a unit cancels (`represents_cancel_unit`,
  `Classification/Reduce.lean`).
* **Necessity** needs no classification. For each test `B` a lattice represents exactly the
  binary lattices not isometric to `B` (`exists_rank2_host`): it is the complement of a unit in
  the lattice of `exists_testRow3_host` (below) for the row of `⟨1⟩ ⊥ B`. The other members of that row
  have no vector of norm 1 (`noUnit_nonLift`), and `⟨1⟩ ⊥ S ≅ ⟨1⟩ ⊥ B` only if `S ≅ B`
  (`isometric_of_lift`, `Classification/Reduce.lean`, from `Represents.antisymm`: two lattices of
  the same rank that represent each other are isometric).

## The 3-universality criteria

`testRow3 i` is row `i + 1` of Table 1 of the preprint, as a set of classes: rows 1 to 3 are the
compulsory lattices `I₃`, `⟨1⟩ ⊥ A₂`, `⟨1, 3, 3⟩`, and rows 4 to 6 are `𝒜`, `ℬ`, `𝒞`. A set
contains the compulsory lattices and meets `𝒜`, `ℬ`, `𝒞` exactly when it meets each row. The
proofs are in the modules up to `Main.lean`.

| Preprint | Lean |
| --- | --- |
| Theorem 1.1: a set of ternary lattices is a 3-criterion set if and only if it meets each row | `MinimalCriteria3Statement.criterion_iff` |
| Theorem 1.1: the six rows are pairwise disjoint | `MinimalCriteria3Statement.disjoint` |
| Theorem 1.1: the compulsory test lattices are exactly `I₃`, `⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩` | `MinimalCriteria3Statement.compulsory_iff` (`isCompulsory_3_iff`, `Main.lean`) |
| Theorem 1.1: the minimal criteria are the selections of one lattice from each row | `MinimalCriteria3Statement.minimal_iff` |
| Theorem 1.1: there are exactly 48 of them | `MinimalCriteria3Statement.card` |
| Lemma 2.1 | `represents_list2_of_tests` (`Criterion2.lean`) |
| Proposition 2.2 | `isUniversal_3_iff_lift`, `represents_list3_of_isUniversal` |
| Lemma 3.1 (and the same for `⟨1, 3, 3⟩`) | `mem_of_isCriterion` |
| Lemma 3.2 | `common_exceptions_testRow3_3`, `common_exceptions_testRow3_4`, `common_exceptions_testRow3_5`, `common_exceptions_testRow3_6` |
| Lemma 3.3 | `not_represents_33` with `short_of_rank_one` (`Classification/Candidates2/Step33.lean`) |
| Corollary 5.1: a nonempty 3-exceptional set contains a row | `ExceptionalSets3Statement.row_subset` |
| Corollary 5.1: the minimal nonempty 3-exceptional sets are the six rows | `ExceptionalSets3Statement.row_exceptional`, `.minimal_iff` |
| Corollary 5.1: the sole exceptions are `I₃`, `⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩` | `ExceptionalSets3Statement.sole_iff` |

### The finiteness theorem is not used

In §3 the paper replaces a criterion set by a finite subset represented by exactly the same
lattices, with the finiteness theorem of Kim, Kim and Oh (J. reine angew. Math. 581 (2005), Theorem
3.3), and Corollary 5.1 gets from §3 a lattice whose exceptional set is exactly a row. The
formalization does not use that theorem. It constructs, for each row, a lattice whose exceptions are
exactly the row (`exists_testRow3_host`, `Universal.lean`):

* The complements `K` in the covers of Lemmas 3.1 and 3.2 have rank at most 3. So it is enough
  to find, for `t = 2, 3, 4`, one lattice `K*` of minimum at least `t` representing every lattice
  of rank at most 3 and minimum at least `t` (`exists_universal_compl`); then `W ⊥ K*` represents
  whatever any `W ⊥ K` represents, and it is a member of the family.
* A reduced ternary form is diagonally dominant: with `σ` the sign of `w`,
  `Γ(a, b, c; u, v, w) = Σ_k c_k ℓ_kᵀ ℓ_k` for `ℓ = e₁, e₂, e₃, e₁ + e₂, e₁ + e₃, e₂ + σ e₃` and
  `c = (a - u - v, b - u - |w|, c - v - |w|, u, v, |w|) ≥ 0`.
* Replace each `c_k ≥ 2t + 1` by `t + 1`. The differences are `0` or at least `t`, and the new
  form still has minimum at least `t`: a replaced term that does not vanish is at least `t + 1`,
  and if all of them vanish the value is unchanged. This *core* has entries at most `3 (2t + 1)`,
  so there are finitely many cores, and one lattice `K₁` of minimum at least `t` contains them all.
* By Lagrange's four-square theorem, `Λ_t = ⟨t, t, t, t⟩ ⊥ ⟨t, t + 1, …, 2t - 1⟩` represents every
  integer `N ≥ t`; six orthogonal copies take the six differences. So `K* = K₁ ⊥ Λ_t⁶`.
* Row 2 needs complements without a copy of `A₂`. The vectors of norm at most `t` of the core
  have the same pairings as in the original lattice, so the core contains `A₂` only if the lattice
  does, and a diagonal lattice with entries at least 2 contains no `A₂`; the same construction
  applies (`ComplP 2 True`).

Consequently the exceptional set of `I₂ ⊥ K*₂` is `{I₃}`, that of `I₅ ⊥ K*₄` is row 6, and so on:
Corollary 5.1 holds with these lattices.

### Map

| Preprint | Lean |
| --- | --- |
| Table 1, the fourteen tests | `testI3`, …, `testG344`, `testRow3_1`, …, `testRow3_6`, `testRowList3` (`Tests.lean`), with the Gram matrices of [`Ternary_criteria_48.csv`](../../python/universality_criteria/expected_output/Ternary_criteria_48.csv); indexed by `tests`, `rowIndex` (`Distinct.lean`) |
| (1), (2) | `exists_units_split`, `represents_complement_one`, `represents_complement` (`Classification/Units.lean`) |
| (3), the rank-6 list | `Classification.list3` (`Classification/Statement.lean`); `list3_I6`, …, `list3_I3_P3` (`Sufficiency.lean`) |
| §3, families closed under orthogonal sums | `exists_common_host` (`Basic.lean`); `testRow3_host_of`, `exists_testRow3_host` (`Universal.lean`) |
| Lemma 3.1, row 1 | `cover1`, `exclusion1` (`Rows12.lean`) |
| Lemma 3.1, row 2; (4) | `Row2Compl`, `represents_A2_orthogonalSum`, `cover2`, `exclusion2` (`Rows12.lean`), with `struct_A2`, `step_A2` of the classification |
| `𝓗(W, t)` | `W.orthogonalSum K` with `MinimumGe t K` (`Basic.lean`); hosts `host3`, …, `host6` (`Tests.lean`) |
| A.1, the reduced basis (5) | `exists_reduced3` (`Reduce3.lean`) |
| A.1, the case `b ≥ 5` | `represents_of_large_b` (`Certificates.lean`), with `rank2_min_of_dominant` |
| A.2, (6) and (7), `c ≥ 8` | `validTail`, `represents_of_validTail`, with `rank2_min_of_det` |
| A.3, `c ≤ 7` | `SCertificate`, `validSmall`, `represents_or_isometric_of_validSmall`, with `rank2MinBox`, `rank2_min_of_box` |
| A.4, Table 2 | `family_cover`; `cover3`, …, `cover6` (`CommonExceptions.lean`) with the data `tail_i`, `small_i` (`Data.lean`) |
| the exceptions of the four families | `exclusionL`, `not_represents_of_exclusionL` (`Certificates.lean`); `exclusion3`, …, `exclusion6` |
| the fourteen classes are distinct | `tests_injective` (`Distinct.lean`) |
| §4, five unit directions | `sufficiency_5` (`Sufficiency.lean`) |
| §4, four unit directions | `sufficiency_4` |
| §4, three unit directions; the claim | `sufficiency_3`; `short_outside`, `into_P4_4`; `a2_pairings`, `a2_chamber`, `a2_extend` for (4) |
| §4, conclusion | `represents_list3_of_rows`, `universal_of_rows` |
| Theorem 1.1 | `minimalCriteria3_of` (`Main.lean`), `minimalCriteria3` (`Theorems.lean`) |
| Corollary 5.1 | `exceptionalSets3_of`, `exceptionalSets3` |

### The finite calculation

The certificates are generated by `scripts/universality_criteria/gen_criteria.py` and checked by
the kernel (`decide +kernel`) on lists of integers; the generator is not trusted. The counts are
those of Table 2 of the preprint:

| Host | `t` | Patterns (`c ≥ 8`) | Matrices `c ≤ 7` | Exceptions | Classes |
| --- | --- | --- | --- | --- | --- |
| `I₄ ⊥ [2,1,4]` | 4 | 63 | 296 | 1 | 1 |
| `I₃ ⊥ P₄` | 4 | 63 | 296 | 8 | 4 |
| `I₄` | 3 | 40 | 195 | 8 | 3 |
| `I₅` | 4 | 63 | 296 | 4 | 4 |

`family_cover` takes two kernel-checked hypotheses per family: for every pattern
`(a, b, u, v, w)` in the range (5) some triple of the list satisfies (7) (`tailOK`), and for
every positive-definite matrix with `b ≤ c ≤ 7` some certificate is valid (`smallOK`). The ranges
are enumerated in the statement itself (`intIcc`), so the coverage is part of what the kernel
checks. An exceptional matrix carries an explicit isometry with a member of the row.

That no member of a family represents a member of its row is a separate search (`exclusionL`, twelve
kernel checks, the largest over about 141,000 triples): for every triple of candidates in `W`,
the residual binary matrix takes a negative value or a value in `[1, t - 1]` at one of eight fixed
vectors (`probes`). The vectors of `W` of norm at most `N` are enumerated in a box justified by
`bounds_of_certificate` (`Classification/Search.lean`), as in the appendix (`x_i² ≤ Q(x)(M⁻¹)_{ii}`).

Building `KimKimOh.UniversalityCriteria.CommonExceptions` takes about four minutes.

### Departures from the preprint

* **The finiteness theorem** is replaced by the universal complement (above).
* **A.3.** A residual matrix of rank at most 1 is given as `m (i, j)ᵀ(i, j)` with `m ≥ t`
  (`SCertificate.r1`) instead of through the quotient by its kernel. For rank 2 the minimum is bounded by a
  check of the box `|s|, |h| ≤ 6` (`rank2MinBox`) instead of testing `⌊-e h / d⌋` and `⌈-e h / d⌉`.
* **A.4.** The symmetry reduction of the enumeration of triples is not needed: the kernel checks
  certificates, and the exclusion search runs over all candidates.
* **A.4, the fourteen classes.** The two lattices of determinant 24 are told apart by a pair of
  orthogonal vectors of norm 3, which `⟨3⟩ ⊥ [3,1,3]` has and `Γ(3,3,4;1,1,-1)` does not
  (`tests_injective`), instead of by orthogonal decomposability.
* **§4, four unit directions.** The bound `|(a, y)| ≤ 1` comes from the Cauchy–Schwarz inequality
  and the absence of units, instead of a shortest representative modulo `ℤa`; the second vector
  comes from `not_represents_33`, which is Lemma 3.3 for any `H` whose vectors of norm at most 3 are
  `0, ±a`.
* **§4, three unit directions.** The choice of simple roots in (4) is the explicit list of seven
  cases `a2_chamber`. In the claim, the test of row 4 is moved into `I₃ ⊥ (P₄ ⊥ ⟨4⟩)` in both
  cases (`into_P4_4`), so only the member `K = ⟨4⟩` of the family is used.
* **Lemma 3.1.** Ternary lattices containing `A₂` are classified by `struct_A2` of the
  classification (`A₂ ⊥ ⟨q⟩` or `[2,1,2,1,γ]` when there is no unit) instead of the coset
  argument.
* **Lemma 2.1.** The paper deduces it from the Kim–Kim–Oh criterion and two rank bounds of Kim, Kim
  and Oh; here it follows from the sufficiency of §4, since `⟨1⟩ ⊥ L` represents the six unit lifts
  (`represents_list2_of_tests`).
* **Proposition 2.2.** It is deduced from the sufficiency of §4 (the unit lifts are one of the
  selections), which also gives the rank-6 sublattice directly.

Not formalized: the remarks of the introduction that are not used in the proofs (the unit lifts
as the only minimal criterion all of whose tests represent 1, the 18 criteria whose tests from `𝒜`,
`ℬ`, `𝒞` do not represent 1, the two whose tests from `𝒜`, `ℬ`, `𝒞` are all orthogonally
indecomposable, and the minima of the four lattices `Γ`).

## Modules

| Module | Contents |
| --- | --- |
| `Statement.lean` | classes of binary and ternary lattices, criterion sets, the rows, exceptional sets; `Criterion2Statement`, `MinimalCriteria3Statement`, `ExceptionalSets3Statement` |
| `Tests.lean` | the fourteen ternary tests, the six rows, the four hosts of Lemma 3.2 |
| `Basic.lean` | `MinimumGe`, `NoUnit`, lattices from their entries, the minimum of a binary form, common hosts |
| `Reduce3.lean` | the reduced basis of a ternary lattice (A.1) |
| `Certificates.lean` | the certificate checkers of Appendix A and their soundness |
| `Data.lean` | the certificates (generated) |
| `CommonExceptions.lean` | Lemma 3.2, with the kernel checks |
| `Rows12.lean` | Lemma 3.1: the families of rows 1 and 2 |
| `Universal.lean` | the universal complement; one lattice for each row |
| `Sufficiency.lean` | §4: a lattice representing a member of every row contains a rank-6 universal one |
| `Distinct.lean` | the fourteen classes are distinct |
| `Main.lean` | Theorem 1.1, Corollary 5.1, Proposition 2.2, from the universality of `Classification.list3` |
| `Criterion2.lean` | Lemma 2.1; the 2-universality criterion, from the universality of `Classification.list2` |
| `Theorems.lean` | the 2-universality criterion, Theorem 1.1, Corollary 5.1 and Proposition 2.2, without hypotheses |

## Building and checking

Run the Lean commands from the directory containing `lakefile.toml` (`lean/` in the release).

```sh
lake build KimKimOh.UniversalityCriteria.Criterion2                   # everything, from the universality of Classification.list2, list3
lake env lean scripts/CheckAxiomsUniversalityCriteria.lean        # axioms of these theorems
lake build KimKimOh.UniversalityCriteria.Theorems                 # without hypotheses; needs the classification
lake env lean scripts/CheckAxiomsUniversalityCriteriaMain.lean    # their axioms
python3 scripts/universality_criteria/gen_criteria.py             # regenerates Data.lean
python3 scripts/universality_criteria/gen_criteria.py --check     # replays the checks, compares with Data.lean
```

The light workflow (CI) builds the modules up to `Criterion2.lean` and runs the first audit; the
full verification builds `Theorems.lean` with the classification and runs both.

The supplement's checker is independent of Lean. From `python/universality_criteria/` of the
release, it reproduces both [reference outputs](../../python/universality_criteria/expected_output/)
byte for byte, which the supplement workflow also checks:

```sh
python3 verify_ternary_criteria.py --csv check.csv > check.txt
cmp expected_output/criteria_verification.txt check.txt
cmp expected_output/Ternary_criteria_48.csv check.csv
```

**Verification record.** On November 24, 2026 (Lean 4.36), `KimKimOh.UniversalityCriteria.Theorems`
was built together with the classification, and both audits passed: `criterion2`,
`minimalCriteria3`, `exceptionalSets3` and the theorems they use depend only on
`propext`, `Classical.choice` and `Quot.sound`. The generator reproduces `Data.lean` byte for byte,
and `gen_criteria.py --check` replays the checks. The
[release verification record](STATUS.md) covers the full Lean build
and the checks of the Python supplement.
