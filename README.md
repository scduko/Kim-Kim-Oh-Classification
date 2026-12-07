# The Kim–Kim–Oh classification and universality criteria

This repository was built to accompany two manuscripts by Scott Duke Kominers:

* **Classification:** *Completing the Kim–Kim–Oh Classification of Minimal-Rank* $`n`$*-Universal Lattices for* $`2 \le n \le 8`$,
  [Hexagon 2611.00952v1](https://hexagonmath.org/2611.00952v1).
  [Search programs and certificates](python/README.md).
* **$3$-Criterion Sets:** *Minimal Criteria for* $`3`$*-Universality*,
  [Hexagon 2612.00625v1](https://hexagonmath.org/2612.00625v1).
  [Checker](python/universality_criteria/README.md) and
  [list](python/universality_criteria/expected_output/Ternary_criteria_48.csv) of the $`48`$ minimal $`3`$-criterion sets.

Along with results from these manuscripts, it formalizes results from the following earlier
papers:

* **Kim–Kim–Oh (1999):** Byeong Moon Kim, Myung-Hwan Kim, and Byeong-Kweon Oh,
  [$`2`$*-universal positive definite integral quinary quadratic forms*](https://doi.org/10.1090/conm/249/03747).
  Theorem 1 and Proposition 3 give the classification for $2 \le n \le 5$, subject to the three
  open cases settled in **Classification**; Theorem 2 gives the six-lattice $2$-universality
  criterion.
* **Oh (2000):** Byeong-Kweon Oh,
  [*Universal* $`\mathbb Z`$*-lattices of minimal rank*](https://doi.org/10.1090/S0002-9939-99-05254-5).
  Theorems 2.3, 2.5, 3.1 and 3.3 and Corollary 3.2 give the classification for $6 \le n \le 8$.
* **Kim–Oh (1997):** Myung-Hwan Kim and Byeong-Kweon Oh,
  *Representations of positive definite senary integral quadratic forms by a sum of squares*.
  [Proposition 3.1](lean/KimKimOh/Genus/KimOh9.lean) states that $I_9$ represents every senary
  lattice of even determinant.
* **$2$-Criterion Set Uniqueness:** Scott Duke Kominers,
  [*Uniqueness of the* $`2`$*-Universality Criterion*](https://arxiv.org/abs/0708.4340v2),
  *Note di Matematica* **28** (2008), 203–206. Theorem 2 proves that the Kim–Kim–Oh criterion is
  the unique minimal $2$-universality criterion.

## Lean formalization

These results form a single Lean 4 development of universal lattices and universality criteria
over $\mathbb Z$, together with computational certificates and their verifiers.

A lattice is $n$-universal if it represents every positive-definite integral lattice of rank $n$.
The development connects the classification of such lattices at the least possible rank with
finite tests for universality. The classification supplies the universal lattices used to prove
sufficiency of the criteria; constructions of lattices with prescribed exceptions prove
necessity. All the results below are proved without additional mathematical hypotheses in the
same Lake project, with root module [`KimKimOh`](lean/KimKimOh.lean).

The table uses the paper labels above; theorem numbers belong to the indicated paper.

| Paper and result | Mathematical content | Lean declaration |
| --- | --- | --- |
| **Classification**, Theorem 1.2(i)–(iii) | $I_3 \perp A_1 \perp A_2$ and $I_3 \perp A_2 \perp \langle3\rangle$ are $3$-universal; $I_6 \perp A_2$ is not $5$-universal. | [`Classification.starredCases`](lean/KimKimOh/Main.lean) |
| **Classification**, Theorem 1.1, completed by Theorem 1.2 | The full classification for $2 \le n \le 8$: the least ranks are $5,6,7,8,13,15,16$, with respectively $11,11,3,2,2,3,1$ isometry classes. | [`Classification.classification_le_8`, `Classification.classification_count`](lean/KimKimOh/Classification/Main.lean) |
| **Oh (2000)**, Theorems 2.3, 2.5, 3.1 and 3.3 and Corollary 3.2 | The classification for $n=6,7,8$: $E_6 \perp I_7$ and $E_7 \perp I_6$; $E_8 \perp I_7$, $E_7 \perp I_8$ and $E_7\,6[1\tfrac12] \perp I_7$; $E_8 \perp I_8$. | [`Classification.classification_6`, `classification_7`, `classification_8`](lean/KimKimOh/Classification/Main.lean) |
| **Kim–Kim–Oh (1999)**, Theorem 2; **$2$-Criterion Set Uniqueness**, Theorem 2 | The six binary test lattices of Kim, Kim, and Oh form the unique minimal $2$-criterion set. | [`UniversalityCriteria.criterion2`](lean/KimKimOh/UniversalityCriteria/Theorems.lean) |
| **$3$-Criterion Sets**, Theorem 1.1 and Table 1 | There are exactly $48$ minimal $3$-criterion sets, each consisting of the three compulsory lattices $I_3$, $\langle1\rangle \perp A_2$, $\langle1,3,3\rangle$ and one choice from each of three sets of sizes $4,3,4$. | [`UniversalityCriteria.minimalCriteria3`](lean/KimKimOh/UniversalityCriteria/Theorems.lean) |
| **$3$-Criterion Sets**, Corollary 5.1 | The six rows of Table 1 are exactly the inclusion-minimal nonempty ternary exceptional sets. | [`UniversalityCriteria.exceptionalSets3`](lean/KimKimOh/UniversalityCriteria/Theorems.lean) |

The declarations are named relative to the root namespace `KimKimOh`: the classification
declarations belong to `KimKimOh.Classification` (for example
`KimKimOh.Classification.classification_le_8`, with the statements and the lists `list2`, …,
`list8`), and the criteria declarations to `KimKimOh.UniversalityCriteria`. The development uses
descriptive names, following the [naming conventions](lean/docs/NAMING.md).

**Index by paper number.** [`KimKimOh/Results.lean`](lean/KimKimOh/Results.lean) restates each
headline result formalized here under its source numbering, as a short application
of the theorem that proves it. Where Kim, Kim, and Oh left a case open, the restatement is the one
completed by Theorem 1.2 of **Classification**, and its docstring says so.
`MinimalCriteria.corollary_4_1` retains its original Lean name; it formalizes Corollary 5.1 of the preprint.


| Paper and result | `KimKimOh/Results.lean` | Proved by |
| --- | --- | --- |
| **Classification**, Theorem 1.1 | `Completion.theorem_1_1` | `Classification.classification_le_8` |
| **Classification**, Theorem 1.2 | `Completion.theorem_1_2` | `Classification.starredCases` |
| **$3$-Criterion Sets**, Theorem 1.1 | `MinimalCriteria.theorem_1_1` | `UniversalityCriteria.minimalCriteria3` |
| **$3$-Criterion Sets**, Corollary 5.1 | `MinimalCriteria.corollary_4_1` | `UniversalityCriteria.exceptionalSets3` |
| **Kim–Kim–Oh (1999)**, Theorem 1 ($n = 2$) | `KKO1999.theorem_1` | `Classification.classification_2` |
| **Kim–Kim–Oh (1999)**, Theorem 2 | `KKO1999.theorem_2` | `UniversalityCriteria.criterion2_sufficiency` |
| **Kim–Kim–Oh (1999)**, Proposition 3 ($n = 3, 4, 5$), completed by **Classification**, Theorem 1.2 | `KKO1999.proposition_3_n3`, `proposition_3_n4`, `proposition_3_n5`; together `KKO1999.proposition_3` | `Classification.classification_3`, `classification_4`, `classification_5` |
| **Oh (2000)**, Theorem 2.3: $E_7 \perp I_6$ is $6$-universal | `Oh2000.theorem_2_3` | `Classification.Sufficiency6.isUniversal_E7I6` |
| **Oh (2000)**, Theorem 2.5: $E_6 \perp I_7$ is $6$-universal | `Oh2000.theorem_2_5` | `Classification.Sufficiency6.isUniversal_E6I7` |
| **Oh (2000)**, Theorem 3.1 ($n = 8$) | `Oh2000.theorem_3_1` | `Classification.classification_8` |
| **Oh (2000)**, Corollary 3.2: $E_8 \perp I_7$ is $7$-universal | `Oh2000.corollary_3_2` | `Classification.Sufficiency8.isUniversal_E8I7` |
| **Oh (2000)**, Theorem 3.3 ($n = 7$) | `Oh2000.theorem_3_3` | `Classification.classification_7` |
| **Kim–Oh (1997)**, Proposition 3.1 | `KimOh1997.proposition_3_1` | `KimOh9.kimOh9` |
| **$2$-Criterion Set Uniqueness**, Theorem 2 | `Kominers2008.theorem_2` | `UniversalityCriteria.criterion2` |

The classification for $n = 6$ as a whole, that $E_6 \perp I_7$ and $E_7 \perp I_6$ are the
$6$-universal lattices of least rank, is `Classification.classification_6`; it is part of
**Classification**, Theorem 1.1.

**Names of the first release.** The first release (v4) named Theorem 1.2 `KimKimOh.mainTheorem`
and its statement `KimKimOh.MainTheorem`. Both remain as deprecated aliases of
`KimKimOh.Classification.starredCases` and `KimKimOh.Classification.StarredCasesStatement`; the
other entry points are new, and the main ones are those of the two tables above.

The [classification-paper correspondence](lean/docs/PAPER_CORRESPONDENCE.md),
[classification guide](lean/docs/CLASSIFICATION.md), and
[criteria guide](lean/docs/UNIVERSALITY_CRITERIA.md) give the detailed maps to supporting results,
including Lemma 2.1 and Proposition 2.2 of **$3$-Criterion Sets**. The
[reading guide](lean/docs/READING_GUIDE.md) follows the organization of the Lean modules.

## Build and verification

From the repository root, build the whole development with the pinned Lean 4.36.0 toolchain:

```sh
cd lean
lake exe cache get
lake build
```

The build compiles every kernel check and takes several hours on four cores. Lake builds one
module per core at a time, and some kernel checks need up to 12 GB each. To build one module at a
time, run `python3 scripts/full_build.py build K` from `lean/`, for `K` from 0 to 6 in order.

The [verification record](lean/docs/STATUS.md) gives the commands and recorded results for the
full build, certificate checks, axiom audits, and kernel replay. The
[provenance guide](lean/docs/PROVENANCE.md) identifies the data and classical results used in the
development, including the vendored subset of Jonathan Hanke's
[QuadFormsKB](https://github.com/jonhanke/quadratic-forms-lean) ([v0.6.1 on Zenodo](https://doi.org/10.5281/zenodo.24348425)).

## Computational certificates

The [Python supplement](python/README.md) for **Classification** contains the search programs,
certificate data, and an exact-arithmetic checker for Certificates 4.1–4.3. These certify the
finite checks in the proof of Theorem 1.2(i)–(ii). With Python 3.10 or later, run from the
repository root:

```sh
cd python
python3 verify_ternary_certificates.py --workers 4
```

The [Python supplement](python/universality_criteria/README.md) for **$`3`$-Criterion Sets**
contains the paper’s checker. It reproduces Table 2 of Appendix A and lists the $`48`$ minimal
$`3`$-criterion sets of Theorem 1.1. With Python 3.9 or later, run from the repository root:

```sh
cd python/universality_criteria
python3 verify_ternary_criteria.py --csv check.csv > check.txt
cmp expected_output/criteria_verification.txt check.txt
cmp expected_output/Ternary_criteria_48.csv check.csv
```

The certificates for the four families in Lemma 3.2 of **$`3`$-Criterion Sets** are generated and
checked by [`gen_criteria.py`](lean/scripts/universality_criteria/gen_criteria.py). To check them
and compare the generated data with the committed Lean file, run from the repository root:

```sh
cd lean
python3 -I scripts/universality_criteria/gen_criteria.py --check
```

The corresponding finite assertions are checked by the Lean kernel as part of the same build.
The [generator guide](lean/scripts/README.md) explains how to reproduce the committed Lean data.

## References

Byeong Moon Kim, Myung-Hwan Kim, and Byeong-Kweon Oh,
“[$`2`$-universal positive definite integral quinary quadratic forms](https://doi.org/10.1090/conm/249/03747),”
in *Integral Quadratic Forms and Lattices*, Contemporary Mathematics **249** (1999), 51–62.
Theorem 1 and Proposition 3 give the classification underlying the first two rows above;
Theorem 2 gives the binary criterion. Section 6, Proposition 3(1) and (3), marks the three open
cases settled by Theorem 1.2 of **Classification**.

Byeong-Kweon Oh, “[Universal $`\mathbb Z`$-lattices of minimal rank](https://doi.org/10.1090/S0002-9939-99-05254-5),”
*Proceedings of the American Mathematical Society* **128** (2000), 683–689.
Theorems 2.3, 2.5, 3.1 and 3.3 and Corollary 3.2: the classification for $6 \le n \le 8$.

Myung-Hwan Kim and Byeong-Kweon Oh, “[Representations of positive definite senary integral
quadratic forms by a sum of squares](https://doi.org/10.1006/jnth.1997.2069),”
*Journal of Number Theory* **63** (1997). Proposition 3.1: $I_9$ represents every senary lattice of even determinant.
