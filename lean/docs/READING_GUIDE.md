# Reading guide

Every module of the formalization, with the title of its module docstring. Within each group the modules are in dependency order: a module comes after the modules it imports. The module docstrings state the results and name the theorems. This file is generated from them.

## The results by paper

Each headline theorem under its number in the paper that proves it.

| Module | Contents |
| --- | --- |
| `KimKimOh/Results.lean` | The results of the library, by paper |

## Statement and assembly

The root, the statement, the lattices of the paper, and the proof of Theorem 1.2 from its parts.

| Module | Contents |
| --- | --- |
| `KimKimOh/Lattices.lean` | The lattices of the paper |
| `KimKimOh/Statement.lean` | Statement of the main theorem |
| `KimKimOh/Hosts.lean` | The quinary lattices `K_j` (`eq:pairs`) |
| `KimKimOh/Assembly.lean` | Assembling Theorem 1.2 |
| `KimKimOh/Main.lean` | Theorem 1.2 |
| `KimKimOh/AxiomAudit.lean` | The axiom audit command |
| `KimKimOh.lean` | Minimal-rank universal lattices |

## Lattices as Gram matrices

Positive-definite integral lattices, isometries, representations, reduced bases.

| Module | Contents |
| --- | --- |
| `KimKimOh/GramLattice.lean` | Positive-definite integral lattices as Gram matrices |
| `KimKimOh/GramLattice/Isometry.lean` | Isometry, the bilinear form, and pullbacks |
| `KimKimOh/Maximal.lean` | Maximal lattices and local representations |
| `KimKimOh/Form3.lean` | Ternary Gram matrices in the coordinates of §3 |
| `KimKimOh/Reduced.lean` | Reduced bases of ternary lattices (§3) |
| `KimKimOh/Overlattice.lean` | Maximal ternary lattices (§2, `eq:maximal`) |
| `KimKimOh/Roots.lean` | Roots of `Iₙ` and the form of `A₂` |
| `KimKimOh/SmallPrimes.lean` | Primes at least 5 |
| `KimKimOh/GramLattice/Reduction2.lean` | Reduced binary lattices |
| `KimKimOh/MaximalMod.lean` | A maximal ternary is nonzero modulo every prime (§2, after `eq:maximal`) |
| `KimKimOh/RootLattices.lean` | The root lattices `Aₙ` |
| `KimKimOh/OfGram.lean` | Lattices of rank 1, 2 and 3 from their Gram entries |

## Theorem 1.2(iii): the quinary exception (§5)

| Module | Contents |
| --- | --- |
| `KimKimOh/Lambda117/Core.lean` | Proposition 5.1 (`prop:exception`): `I₆ ⊥ A₂` does not represent `Λ₁₁₇` |
| `KimKimOh/Lambda117.lean` | Theorem 1.2(iii): `I₆ ⊥ A₂` is not 5-universal (`sec:five`) |

## From QuadFormsKB: genera and the local–global principle

The bridge from `GramLattice` to Hanke's integral forms, the genera of `K₃`, `K₉` and of `⟨1, 1, 2⟩ ⊥ A₂`, and the cases of Kim–Kim–Oh's Theorem 1 used by the paper.

| Module | Contents |
| --- | --- |
| `KimKimOh/Bridge/Padic.lean` | Local representations modulo every `pᵏ` are `p`-adic representations |
| `KimKimOh/Genus/K3K9Symbols.lean` | `K₃` and `K₉`: genus symbols, local masses, automorphism counts |
| `KimKimOh/Bridge/Transfer.lean` | From `GramLattice` to Hanke's integral forms |
| `KimKimOh/Genus/K3K9.lean` | Class number 1 of `K₃` and `K₉`, and the local–global principle for them |
| `KimKimOh/Bridge/LocalGlobal.lean` | `lem:functional`, global part |
| `KimKimOh/Genus/Kko113.lean` | Kim–Kim–Oh, Theorem 1, for `⟨1, 1, 3⟩ ⊥ A₂` |
| `KimKimOh/Genus/Kko112HardData.lean` | Data for the doubly hard binaries of `⟨1, 1, 2⟩ ⊥ A₂` (generated) |
| `KimKimOh/Genus/Kko112Data.lean` | Data for `⟨1, 1, 2⟩ ⊥ A₂` (generated) |
| `KimKimOh/Genus/Kko112Local.lean` | `⟨1, 1, 2⟩ ⊥ A₂` is locally 2-universal |
| `KimKimOh/Genus/Kko112HardLocal.lean` | Doubly hard binaries: through `N = ⟨1, 1⟩ ⊥ A₂` |
| `KimKimOh/Genus/Kko112Sieve.lean` | A sieve for Kim–Kim–Oh, §4 |
| `KimKimOh/Genus/Kko112Hard.lean` | Doubly hard binaries are represented by `⟨1, 1, 2⟩ ⊥ A₂` (Kim–Kim–Oh, §4) |
| `KimKimOh/Genus/Kko112Genus.lean` | The genus of `K₂₂ = ⟨1, 1, 2⟩ ⊥ A₂`: two classes |
| `KimKimOh/Genus/Kko112FromK6.lean` | From `K₆` to `K₂₂`: Lemma 1 of Kim–Kim–Oh, §4 |
| `KimKimOh/Genus/Kko112.lean` | Kim–Kim–Oh, Theorem 1, for `⟨1, 1, 2⟩ ⊥ A₂` |

## Local representations (§2, `lem:functional`, `lem:local-precision`)

| Module | Contents |
| --- | --- |
| `KimKimOh/Local/Rank2Data.lean` | Local witnesses for binary sources (generated) |
| `KimKimOh/Local/Basic.lean` | Local representations and the shape of the hosts |
| `KimKimOh/Local/Hensel.lean` | Hensel's lemma for representations of quadratic forms |
| `KimKimOh/Local/Precision.lean` | `lem:local-precision` |
| `KimKimOh/Local/Diagonal.lean` | The diagonal bases at 2 and 3 (§2) |
| `KimKimOh/Local/OddPrime.lean` | Seeds over finite fields (`lem:functional`) |
| `KimKimOh/Local/LargePrimes.lean` | `lem:functional` at the primes `p ≥ 5` |
| `KimKimOh/Local/Rank2.lean` | Binary sources: `K₉` is locally 2-universal |

## The correction and the choice of coefficients (§3, §4.1)

| Module | Contents |
| --- | --- |
| `KimKimOh/Correction.lean` | The correction `C = G - s λλᵀ` (`eq:highcost`, `eq:sectionbound`) |
| `KimKimOh/ExcludedClasses.lean` | Excluded residue classes |
| `KimKimOh/ScalarSlice.lean` | `lem:scalar-slice` |
| `KimKimOh/Compute/Primes.lean` | The primes from 5 to 113 (computational definition) |
| `KimKimOh/Primes.lean` | The primes from 5 (`sec:high`) |
| `KimKimOh/Compute/Windows.lean` | The windows `g_t` (computational definitions) |
| `KimKimOh/Windows.lean` | Sieve windows for arithmetic progressions (`sec:high`, `app:prescriptions`) |
| `KimKimOh/Choice.lean` | Choosing the two coefficients (`sec:high`) |
| `KimKimOh/Compute/HighBound.lean` | The options of a local case and the bounds `high` (computational definitions) |
| `KimKimOh/HighBound.lean` | The bounds `H_j(a, t)` (`sec:high`, `app:prescriptions`) |

## Local tables and profiles at 2 and 3 (`app:correction-tests`, `app:prescriptions`)

Generated data (`Tables/Data/`) and its kernel checks (`Tables/Check*`, `Tables/ProfileCheck*`).

| Module | Contents |
| --- | --- |
| `KimKimOh/Tables/Bits.lean` | Bitsets for the local tables (`app:correction-tests`) |
| `KimKimOh/Tables/Accept3.lean` | Certified local tables at 3 (`app:correction-tests`) |
| `KimKimOh/Tables/Accept2.lean` | Certified local tables at 2 (`app:correction-tests`) |
| `KimKimOh/Tables/Profiles3.lean` | The sets `𝒰_{j,3}(σ)` and the profiles at 3 (`sec:high`, `app:correction-tests`, `app:prescriptions`) |
| `KimKimOh/Tables/Profiles2.lean` | The sets `𝒰_{j,2}(σ)` and the profiles at 2 (`app:correction-tests`, `app:prescriptions`) |
| `KimKimOh/Tables/Data/ChunkData.lean` | Per-chunk profile masks and worst-step tables (generated) |
| `KimKimOh/Tables/Data/ProfileData.lean` | Profiles of the maximal residues (generated) |
| `KimKimOh/HostDataChecks.lean` | Kernel checks of the data of the two host decompositions |
| `KimKimOh/Tables/Data/T32.lean` | The local table of K₃ at 2 (generated) |
| `KimKimOh/Tables/ProfileCheck32.lean` | The kernel check of the profiles and k-steps of K₃ at 2 (generated) |
| `KimKimOh/Tables/Data/T33.lean` | The local table of K₃ at 3 (generated) |
| `KimKimOh/Tables/ProfileCheck33_0.lean` … `_8` | The kernel check of the profiles and k-steps of K₃ at 3 (generated) (9 modules) |
| `KimKimOh/Tables/Data/T92.lean` | The local table of K₉ at 2 (generated) |
| `KimKimOh/Tables/ProfileCheck92.lean` | The kernel check of the profiles and k-steps of K₉ at 2 (generated) |
| `KimKimOh/Tables/Data/T93.lean` | The local table of K₉ at 3 (generated) |
| `KimKimOh/Tables/ProfileCheck93_0.lean` … `_8` | The kernel check of the profiles and k-steps of K₉ at 3 (generated) (9 modules) |
| `KimKimOh/Tables/ProfileChecks.lean` | The chunk checks of both hosts at 2 and 3 |
| `KimKimOh/Tables/Check32.lean` | The kernel check of the local table of K₃ at 2 (generated) |
| `KimKimOh/Tables/Check92.lean` | The kernel check of the local table of K₉ at 2 (generated) |
| `KimKimOh/Tables/Check33.lean` | The kernel check of the local table of K₃ at 3 (generated) |
| `KimKimOh/Tables/Check93.lean` | The kernel check of the local table of K₉ at 3 (generated) |
| `KimKimOh/Tables/Soundness.lean` | The local tests at 2 and 3 (`app:correction-tests`) |
| `KimKimOh/HostData.lean` | The two host decompositions |
| `KimKimOh/Tables/Data/TermTables.lean` | The tables of the last-column test (generated) |

## The finite part (§4.2, `sec:finite`, `app:bounded`)

The first pass, the region, the enumeration and the last-column test, with the kernel loops. The `Compute/` modules hold the computational definitions; their specifications are proved in the module of the same name outside `Compute/`.

| Module | Contents |
| --- | --- |
| `KimKimOh/Compute/Loops.lean` | Loops for the kernel (computational definitions) |
| `KimKimOh/Loops.lean` | Specifications of the kernel loops |
| `KimKimOh/FirstPass.lean` | The first pass of `sec:finite`: one direction for a whole binary block |
| `KimKimOh/Compute/WindowBound.lean` | The window bound of the first pass (computational definitions) |
| `KimKimOh/WindowBound.lean` | A computable bound for the sieve sum of the first pass |
| `KimKimOh/Compute/Pass.lean` | The first-pass test of a block, and its kernel-fast copy (computational definitions) |
| `KimKimOh/PassCheck.lean` | The kernel test of a binary block in the first pass |
| `KimKimOh/Compute/Region.lean` | The class bounds and the table of block bounds (computational definitions) |
| `KimKimOh/Region.lean` | The region of binary blocks left by `sec:high` |
| `KimKimOh/RegionCover.lean` | Every exception lies in the region (`sec:high`, `sec:finite`, `app:prescriptions`) |
| `KimKimOh/Compute/Enum.lean` | The enumeration of the region (computational definitions) |
| `KimKimOh/Enum.lean` | Enumerating the region (`sec:finite`, `app:bounded`) |
| `KimKimOh/Compute/Terminal.lean` | The last-column test and the terminal enumeration of `sec:finite` (computational definitions) |
| `KimKimOh/TermCover.lean` | The last-column test: classes, tables and options (`sec:finite`) |
| `KimKimOh/TermLifts.lean` | The terminal enumeration and its witnesses (`sec:finite`, `app:bounded`) |
| `KimKimOh/Normalize.lean` | Normalizing the signs of the last column (`app:bounded`) |
| `KimKimOh/TermBatches.lean` | Assembling the batch checks of the last-column test |
| `KimKimOh/MinTwoOfChecks.lean` | The finite part of §4 from its checks |
| `KimKimOh/ListAll.lean` | Conjunctions over a list |
| `KimKimOh/Compute/Dispatch.lean` | The dispatcher by ranges of `a` (computational definitions) |
| `KimKimOh/DispatchRanges.lean` | The dispatcher from its ranges |

## Generated kernel checks of the finite part

`FirstPassChecks/` is written by `scripts/firstpass/gen_enum.py` from the lists that the Lean programs `scripts/firstpass/Heavy.lean` and `RegionEval.lean` compute; `Terminal/` is written by `scripts/terminal/gen_terminal.py` from the supplement's records.

| Module | Contents |
| --- | --- |
| `KimKimOh/FirstPassChecks/Data3.lean` | The pairs `(a, t)` enumerated for K3 and the blocks left by the whole-block test (generated) |
| `KimKimOh/FirstPassChecks/Dispatch3_0.lean` … `_4` | The dispatcher checks for K3 by ranges of `a` (generated) (5 modules) |
| `KimKimOh/FirstPassChecks/Enum3_0.lean` … `_1` | First-pass enumeration checks for K3 (generated) (2 modules) |
| `KimKimOh/FirstPassChecks/All3.lean` | All first-pass enumeration checks for K3 (generated) |
| `KimKimOh/FirstPassChecks/Data9.lean` | The pairs `(a, t)` enumerated for K9 and the blocks left by the whole-block test (generated) |
| `KimKimOh/FirstPassChecks/Dispatch9_0.lean` … `_6` | The dispatcher checks for K9 by ranges of `a` (generated) (7 modules) |
| `KimKimOh/FirstPassChecks/Enum9_0.lean` … `_20` | First-pass enumeration checks for K9 (generated) (21 modules) |
| `KimKimOh/FirstPassChecks/All9.lean` | All first-pass enumeration checks for K9 (generated) |
| `KimKimOh/Terminal/Blocks3.lean` | The blocks of the last-column test for K3 and their batches (generated) |
| `KimKimOh/Terminal/Batches3_0.lean` … `_22` | Certificates and checks of the last-column test for K3 (generated) (23 modules) |
| `KimKimOh/Terminal/All3.lean` | All batches of the last-column test for K3 (generated) |
| `KimKimOh/Terminal/Blocks9.lean` | The blocks of the last-column test for K9 and their batches (generated) |
| `KimKimOh/Terminal/Batches9_0.lean` … `_19` | Certificates and checks of the last-column test for K9 (generated) (20 modules) |
| `KimKimOh/Terminal/All9.lean` | All batches of the last-column test for K9 (generated) |
| `KimKimOh/Terminal/TabCheck.lean` | Kernel checks of the tables of the last-column test (generated) |

## The classification for 6 ≤ n ≤ 8 (Oh 2000): universality of the listed lattices

The 6-universality of `E₆ ⊥ I₇` and `E₇ ⊥ I₆` (`Sufficiency6/`), the 7-universality of `E₈ ⊥ I₇`, `E₇ ⊥ I₈` and `E₇6[1½] ⊥ I₇` (`Sufficiency7/`), the 8-universality of `E₈ ⊥ I₈` (`Sufficiency8/`), with the genera and automorphism bounds they use and the local universality at 2 of `I₁₀`, `I₁₁`, `I₈ ⊥ A₁` and `A₂ ⊥ I₈` (`Genus/Pieces*`, `Genus/TwoAdicI/`).

| Module | Contents |
| --- | --- |
| `KimKimOh/Classification/Sufficiency8/Code.lean` | A word of weight 3 to 9 (or 2 to 6) in the annihilator modulo 2 |
| `KimKimOh/Classification/Sufficiency6/Code.lean` | The annihilator modulo 2 of a matrix `ℤ^{8×6}` |
| `KimKimOh/Classification/Sufficiency7/E7A1Data.lean` | The sublattices of type `E₇ ⊥ A₁` of `E₈` (generated) |
| `KimKimOh/Classification/Sufficiency7/Index2.lean` | Sublattices of `E₈` of rank at most 7 lie in `E₇ ⊥ A₁` or in `D₈` |
| `KimKimOh/Classification/Sufficiency8/Embed.lean` | `D_s ⊥ I_{11−s}` is represented by `E₈ ⊥ I₈` |
| `KimKimOh/Classification/Sufficiency8/Nine.lean` | `N_w` is represented by `E₈ ⊥ I₆` |
| `KimKimOh/Genus/E8A2/Defs.lean` | `E₈ ⊥ A₂` |
| `KimKimOh/Genus/E8A2/Mass.lean` | The mass of the genus of `E₈ ⊥ A₂` |
| `KimKimOh/Genus/E8A2/Aut.lean` | `|Aut(E₈ ⊥ A₂)| = |W(E₈)| · |Aut(A₂)| = 8360755200` |
| `KimKimOh/Genus/E8A2/ClassOne.lean` | `E₈ ⊥ A₂` has class number one |
| `KimKimOh/Classification/Sufficiency8/Hard.lean` | The hard case of `n = 8`: `u^⊥` is represented by `E₈ ⊥ A₂` |
| `KimKimOh/Genus/Pieces.lean` | Block sums of 2-adic pieces |
| `KimKimOh/Genus/TwoAdicI/I10Checks0.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I10Checks1.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I10Checks2.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I10Checks3.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I10.lean` | `I_10` represents every form of rank 7 over `ℤ₂` (generated) |
| `KimKimOh/Genus/TwoAdicI/I11Checks0.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11Checks1.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11Checks2.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11Checks3.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11Checks4.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11Checks5.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11Checks6.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11Checks7.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I11.lean` | `I_11` represents every form of rank 8 over `ℤ₂` (generated) |
| `KimKimOh/Genus/TwoAdicI/Local.lean` | `I_{n+3}` represents every form of rank `n` over every `ℤ_p`, for `n = 7, 8` |
| `KimKimOh/Classification/Sufficiency8.lean` | The classification for `n = 8` (Oh, Theorem 3.1) |
| `KimKimOh/Classification/Sufficiency7/E7I8.lean` | `E₇ ⊥ I₈` is 7-universal (Oh, Theorem 3.3) |
| `KimKimOh/Genus/I8A1/Defs.lean` | `I₈ ⊥ A₁` |
| `KimKimOh/Genus/I8A1/Mass.lean` | The mass of the genus of `I₈ ⊥ A₁` |
| `KimKimOh/Genus/E7A1/Aut.lean` | `|Aut(E₇ ⊥ A₁)| ≤ |Aut(E₈)| / 120` and `|Aut(E₇)| ≤ |Aut(E₈)| / 240` |
| `KimKimOh/Genus/I8A1/Genus.lean` | The genus of `I₈ ⊥ A₁`: two classes |
| `KimKimOh/Genus/PiecesW.lean` | Witnesses for diagonal lattices `diag(1, …, 1, 2)` |
| `KimKimOh/Genus/TwoAdicI/I8A1Checks0.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I8A1Checks1.lean` |  |
| `KimKimOh/Genus/TwoAdicI/I8A1.lean` | `I_8 ⊥ ⟨2⟩` represents every form of rank 6 over `ℤ₂` (generated) |
| `KimKimOh/Genus/I8A1/Local.lean` | `I₈ ⊥ A₁` is locally 6-universal |
| `KimKimOh/Genus/E7A1/Defs.lean` | `E₇ ⊥ A₁` |
| `KimKimOh/Genus/E7A1/Mass.lean` | The mass of the genus of `E₇ ⊥ A₁` |
| `KimKimOh/Genus/E7A1/ClassOne.lean` | `E₇ ⊥ A₁` has class number one |
| `KimKimOh/Classification/Sufficiency6/E7I6.lean` | `E₇ ⊥ I₆` is 6-universal (Oh, Theorem 2.3) |
| `KimKimOh/Classification/Sufficiency6/Code10.lean` | A word of weight 3 to 5 in the annihilator of `ℤ^{10×6}` modulo 2 |
| `KimKimOh/Classification/Sufficiency6/E6Rep.lean` | Sublattices of `I₁₀`, and even sublattices of `I₁₁`, of rank 6 are represented by `E₆ ⊥ I₇` |
| `KimKimOh/Genus/E6I2/Defs.lean` | `E₆ ⊥ I₂` and `⟨3⟩ ⊥ I₇` |
| `KimKimOh/Genus/E6I2/Mass.lean` | The mass of the genus of `⟨3⟩ ⊥ I₇` |
| `KimKimOh/Genus/E6I2/Aut.lean` | `|Aut(E₆)| ≤ 103680` |
| `KimKimOh/Genus/E6I2/Genus.lean` | The genus of `⟨3⟩ ⊥ I₇`: two classes |
| `KimKimOh/Genus/PiecesA2.lean` | Witnesses for `A₂ ⊥ I_k` |
| `KimKimOh/Classification/Sufficiency7/A2I8Defs.lean` | Notation for the sublattices of `A₂ ⊥ I₈` |
| `KimKimOh/Classification/Sufficiency7/Mod3.lean` | The annihilator modulo a prime |
| `KimKimOh/Classification/Sufficiency7/A2I8Case.lean` | One case of a sublattice of `A₂ ⊥ I₈` |
| `KimKimOh/Classification/Sufficiency6/E7Host.lean` | Index-`p` sublattices of `E₇` |
| `KimKimOh/Classification/Sufficiency6/E7Forests.lean` | The forests of simple reflections for `E₇` modulo 3 and 2 |
| `KimKimOh/Classification/Sufficiency6/SumSquares.lean` | Senary sums of squares are represented by `E₆ ⊥ I₇` |
| `KimKimOh/Classification/Sufficiency6/E6I7.lean` | `E₆ ⊥ I₇` is 6-universal (Oh, Theorem 2.5) |
| `KimKimOh/Genus/A2I7/Defs.lean` | `A₂ ⊥ I₇` and `E₇g ⊥ I₁` |
| `KimKimOh/Genus/A2I7/Mass.lean` | The mass of the genus of `A₂ ⊥ I₇` |
| `KimKimOh/Genus/E7g/Aut.lean` | `E₇g`: no vectors of norm 1, and `|Aut(E₇g)| ≤ 2·|Aut(E₇)| = 5806080` |
| `KimKimOh/Genus/A2I7/Genus.lean` | The genus of `A₂ ⊥ I₇`: two classes |
| `KimKimOh/Classification/Sufficiency7/Hard7Local.lean` | Local representations by `A₂ ⊥ I₇` at odd primes |
| `KimKimOh/Classification/Sufficiency7/Hard7Two.lean` | Local representations by `A₂ ⊥ I₇` at 2 |
| `KimKimOh/Classification/Sufficiency7/A2I8Data.lean` |  |
| `KimKimOh/Classification/Sufficiency7/A2I8Branch.lean` | Sublattices of `A₂ ⊥ I₈` of rank 7 |
| `KimKimOh/Classification/Sufficiency7/A2I8Main.lean` | Sublattices of `A₂ ⊥ I₈` of rank 7: the case analysis |
| `KimKimOh/Genus/A2I8/Defs.lean` | `A₂ ⊥ I₈` and `E₇g ⊥ I₂` |
| `KimKimOh/Genus/A2I8/Mass.lean` | The mass of the genus of `A₂ ⊥ I₈` |
| `KimKimOh/Genus/A2I8/Genus.lean` | The genus of `A₂ ⊥ I₈`: two classes |
| `KimKimOh/Genus/TwoAdicI/A2I8Checks0.lean` |  |
| `KimKimOh/Genus/TwoAdicI/A2I8Checks1.lean` |  |
| `KimKimOh/Genus/TwoAdicI/A2I8Checks2.lean` |  |
| `KimKimOh/Genus/TwoAdicI/A2I8Checks3.lean` |  |
| `KimKimOh/Genus/TwoAdicI/A2I8.lean` | `A_2 ⊥ I_8` represents every form of rank 7 over `ℤ₂` (generated) |
| `KimKimOh/Genus/A2I8/Local.lean` | `A₂ ⊥ I₈` is locally 7-universal |
| `KimKimOh/Classification/Sufficiency7/E7gI7.lean` | `E₇g ⊥ I₇` is 7-universal (Oh, Theorem 3.3), given the remaining case |
| `KimKimOh/Classification/Sufficiency7/Hard7.lean` | The remaining case of `E₇g ⊥ I₇`, and its 7-universality (Oh, Theorem 3.3) |
| `KimKimOh/Classification/Sufficiency7.lean` | The classification for `n = 7` (Oh, Theorem 3.3) |

## The classification: statement, candidates, assembly

The statement (`Classification.ClassificationStatement`, the lists `list2`, …, `list8`), the reduction of every `n`-universal lattice of minimal rank to the candidates (`Candidates2`, `Candidates4`, `Candidates6`, `Candidates7`, `Candidates8`), the assembly for `n ≤ 5` (`Sufficiency.lean`) and for `2 ≤ n ≤ 8` with the class counts (`Main.lean`); the classification's statements and theorems are in the namespace `KimKimOh.Classification`, beside shared lattice infrastructure in `KimKimOh`. The map to Kim–Kim–Oh and Oh is `lean/docs/CLASSIFICATION.md`.

| Module | Contents |
| --- | --- |
| `KimKimOh/Classification/EvenCoords.lean` | Coordinates of even sum (the code argument of Oh's Lemma 2.2) |
| `KimKimOh/Classification/Lattices.lean` | The lattices of the classification |
| `KimKimOh/Classification/LatticesE.lean` | The exceptional lattices of Oh's lists |
| `KimKimOh/Classification/Statement.lean` | The classification of `n`-universal lattices of minimal rank, `2 ≤ n ≤ 8` |
| `KimKimOh/Classification/Inputs.lean` | Local–global principle and local universality |
| `KimKimOh/Classification/Split.lean` | A sublattice and its orthogonal complement |
| `KimKimOh/Classification/Orth.lean` | Orthogonal sums and the standard lattices |
| `KimKimOh/Classification/Short.lean` | Vectors of given norm in `Iₖ` |
| `KimKimOh/Classification/Candidates2/Lemmas.lean` | The steps of the 2-universal candidate list (KKO §3) |
| `KimKimOh/Classification/Candidates2/Step33.lean` | The step `⟨3, 3⟩` of KKO §3 |
| `KimKimOh/Classification/Candidates2/StepA2.lean` | Lattices containing `A₂` (KKO §3, subcase 2) |
| `KimKimOh/Classification/Candidates2/Step23.lean` | The step `⟨2, 3⟩` of KKO §3 |
| `KimKimOh/Classification/Candidates2.lean` | The 2-universal lattices of rank at most 5 are on the list (KKO §3) |
| `KimKimOh/Classification/Units.lean` | Unit vectors |
| `KimKimOh/Classification/Indecomp.lean` | Additive indecomposability (Oh, §1) |
| `KimKimOh/Classification/Candidates8.lean` | The candidates for `n = 8` (Oh, Theorem 3.1) |
| `KimKimOh/Classification/Reduce.lean` | Reduction to `n = 2` (KKO, Proposition 3) |
| `KimKimOh/Classification/Search.lean` | Kernel searches for representations |
| `KimKimOh/Classification/Candidates4/Exclusions.lean` | Eight non-representation facts (KKO, Proposition 3) (generated) |
| `KimKimOh/Classification/Candidates4.lean` | The candidates for `n = 4` and `n = 5` (KKO, Proposition 3) |
| `KimKimOh/Classification/KimOh.lean` | Complements of roots in `I₉` (KKO, proof of Proposition 3) |
| `KimKimOh/Classification/Distinct.lean` | The entries of each list are distinct classes |
| `KimKimOh/Classification/Sufficiency.lean` | The classification for `n ≤ 5` (KKO, Theorem 1 and Proposition 3) |
| `KimKimOh/Classification/Schur.lean` | Projections onto a sublattice (Bessel's inequality in integers) |
| `KimKimOh/Classification/Extend.lean` | Extending a basis of a maximal sublattice |
| `KimKimOh/Classification/ExceptionalData.lean` | Data for `E₆`, `E₇` and the lattices of Oh's arguments (generated) |
| `KimKimOh/Classification/Exceptional.lean` | `E₆` and `E₇`: classes, the values of the dual form, maximality |
| `KimKimOh/Classification/Unique.lean` | Three uniqueness statements of Oh (2000) |
| `KimKimOh/Classification/Candidates6.lean` | The candidates for `n = 6` (Oh, §2) |
| `KimKimOh/Classification/Candidates7.lean` | The candidates for `n = 7` (Oh, Corollary 3.2 and Theorem 3.3) |
| `KimKimOh/Classification/Main.lean` | The classification of `n`-universal lattices of minimal rank, `2 ≤ n ≤ 8` |

## The classification for 2 ≤ n ≤ 5: universality of the listed lattices

Class number 1 by the mass formula (`ClassNumberOne2/`, `ClassNumberOne3/`, `ClassNumberOneN/`, with the cores of the Hanke forms in `Cores.lean`), local universality at 2 by normal forms (`TwoAdic*`) and at the odd primes, and Kim–Oh's theorem for `I₉` (`KimOh9*`). Most are generated by `scripts/classification/`.

| Module | Contents |
| --- | --- |
| `KimKimOh/Genus/KimOh9Data.lean` | The sublattices of type `D₈` of `E₈` (generated) |
| `KimKimOh/Genus/KimOh9D8.lean` | Sublattices of `E₈` with a radical vector modulo 2 lie in a copy of `D₈` |
| `KimKimOh/Genus/Common.lean` | Common lemmas for class number 1 computations |
| `KimKimOh/Local/PrecisionP.lean` | `lem:local-precision` at an odd prime |
| `KimKimOh/Genus/LocalGeneric.lean` | Local representations of binaries by a quinary host: generic criteria |
| `KimKimOh/Genus/LocalRank3.lean` | Local representations of ternaries at odd primes |
| `KimKimOh/Genus/TwoAdicData.lean` | Data for the 2-adic normal forms (generated) |
| `KimKimOh/Genus/TwoAdic.lean` | 2-adic normal forms of binaries and ternaries |
| `KimKimOh/Genus/OddNormalForm.lean` | `p`-adic normal forms of ternaries at an odd prime |
| `KimKimOh/Genus/NAry.lean` | Splitting off a unit from an `n`-ary form |
| `KimKimOh/Genus/TwoAdicN.lean` | 2-adic normal forms in every rank |
| `KimKimOh/Genus/TwoAdic6Data.lean` | Data for the 2-adic normal forms of rank 6 (generated) |
| `KimKimOh/Genus/TwoAdic5Data.lean` | Data for the 2-adic normal forms of rank 5 (generated) |
| `KimKimOh/Genus/TwoAdic4Data.lean` | Data for the 2-adic normal forms of rank 4 (generated) |
| `KimKimOh/Genus/TwoAdic4.lean` | Forms of rank 4 at `2` (generated) |
| `KimKimOh/Genus/TwoAdic5.lean` | Forms of rank 5 at `2` (generated) |
| `KimKimOh/Genus/TwoAdic6Defs.lean` | Forms of rank 6 at `2` (generated) |
| `KimKimOh/Genus/KimOh9LocalDefs.lean` | The witnesses for `I₉` at `2` (generated) |
| `KimKimOh/Genus/KimOh9LocalChecks0.lean` | The witnesses for `I₉` at `2`: kernel checks, part 1 of 4 (generated) |
| `KimKimOh/Genus/KimOh9LocalChecks1.lean` | The witnesses for `I₉` at `2`: kernel checks, part 2 of 4 (generated) |
| `KimKimOh/Genus/KimOh9LocalChecks2.lean` | The witnesses for `I₉` at `2`: kernel checks, part 3 of 4 (generated) |
| `KimKimOh/Genus/KimOh9LocalChecks3.lean` | The witnesses for `I₉` at `2`: kernel checks, part 4 of 4 (generated) |
| `KimKimOh/Genus/TwoAdic6Checks0.lean` | Forms of rank 6 at `2`: table checks, part 1 of 4 (generated) |
| `KimKimOh/Genus/TwoAdic6Checks1.lean` | Forms of rank 6 at `2`: table checks, part 2 of 4 (generated) |
| `KimKimOh/Genus/TwoAdic6Checks2.lean` | Forms of rank 6 at `2`: table checks, part 3 of 4 (generated) |
| `KimKimOh/Genus/TwoAdic6Checks3.lean` | Forms of rank 6 at `2`: table checks, part 4 of 4 (generated) |
| `KimKimOh/Genus/TwoAdic6.lean` | Forms of rank 6 at `2` (generated) |
| `KimKimOh/Genus/SplitOne.lean` | Splitting off `⟨1⟩` at an odd prime |
| `KimKimOh/Genus/Cores.lean` | The cores of the Hanke forms (generated) |
| `KimKimOh/Genus/ClassNumberOneN/I8.lean` | `I₈`: class number 1 (generated) |
| `KimKimOh/Genus/ClassNumberOneN/I7.lean` | `I₇`: class number 1 (generated) |
| `KimKimOh/Genus/Zeta3.lean` | `ζ_D(3)` for the determinants of `Classification.classNumberOne3` |
| `KimKimOh/Genus/ClassNumberOne3/I5.lean` | `⟨1⟩ ⊥ I₅`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/List4/I7.lean` | `I₇` is 4-universal (generated) |
| `KimKimOh/Genus/List5/I8.lean` | `I₈` is 5-universal (generated) |
| `KimKimOh/Genus/KimOh9Local.lean` | `I₉` represents every senary lattice over every `ℤ_p` (generated) |
| `KimKimOh/Genus/KimOh9.lean` | Kim–Oh: `I₉` represents every senary lattice of even determinant |
| `KimKimOh/Genus/ClassNumberOneN/I5A2.lean` | `I₅ ⊥ A₂`: class number 1 (generated) |
| `KimKimOh/Genus/ClassNumberOne2/I5.lean` | `I₅`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/D11112.lean` | `⟨1, 1, 1, 1, 2⟩`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/D11113.lean` | `⟨1, 1, 1, 1, 3⟩`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/D11122.lean` | `⟨1, 1, 1, 2, 2⟩`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/D11123.lean` | `⟨1, 1, 1, 2, 3⟩`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/I3A2.lean` | `I₃ ⊥ A₂`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/I3L213.lean` | `I₃ ⊥ [2, 1, 3]`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/I2L21212.lean` | `I₂ ⊥ [2, 1, 2, 1, 2]`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2/I2L21213.lean` | `I₂ ⊥ [2, 1, 2, 1, 3]`: class number 1 and local 2-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne2.lean` | The nine lattices of `Classification.classNumberOne2`: class number 1 and local 2-universality |
| `KimKimOh/Genus/ClassNumberOne3/D11112.lean` | `⟨1⟩ ⊥ ⟨1, 1, 1, 1, 2⟩`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne3/D11113.lean` | `⟨1⟩ ⊥ ⟨1, 1, 1, 1, 3⟩`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne3/D11122.lean` | `⟨1⟩ ⊥ ⟨1, 1, 1, 2, 2⟩`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne3/I3A2.lean` | `⟨1⟩ ⊥ I₃ ⊥ A₂`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne3/I3L213.lean` | `⟨1⟩ ⊥ I₃ ⊥ [2, 1, 3]`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne3/I2L21212.lean` | `⟨1⟩ ⊥ I₂ ⊥ [2, 1, 2, 1, 2]`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne3/I2L21213.lean` | `⟨1⟩ ⊥ I₂ ⊥ [2, 1, 2, 1, 3]`: class number 1 and local 3-universality (generated) |
| `KimKimOh/Genus/ClassNumberOne3.lean` | The eight lattices of `Classification.classNumberOne3`: class number 1 and local 3-universality |
| `KimKimOh/Genus/ClassNumberOneN/I6A1.lean` | `I₆ ⊥ A₁`: class number 1 (generated) |
| `KimKimOh/Genus/List4/I6A1.lean` | `I₆ ⊥ A₁` is 4-universal (generated) |
| `KimKimOh/Genus/List4/I5A2.lean` | `I₅ ⊥ A₂` is 4-universal (generated) |

## Universality criteria

The 2-universality criterion and the minimal criteria for 3-universality (`lean/docs/UNIVERSALITY_CRITERIA.md`).

| Module | Contents |
| --- | --- |
| `KimKimOh/UniversalityCriteria/Basic.lean` | Tools for the minimal criteria for 3-universality |
| `KimKimOh/UniversalityCriteria/Reduce3.lean` | Reduction of a ternary lattice (Appendix A.1) |
| `KimKimOh/UniversalityCriteria/Certificates.lean` | The finite representation calculation (Appendix A): checkers and their soundness |
| `KimKimOh/UniversalityCriteria/Data.lean` | Certificates for Lemma 3.2 (generated) |
| `KimKimOh/UniversalityCriteria/Tests.lean` | The fourteen ternary tests and the four hosts |
| `KimKimOh/UniversalityCriteria/CommonExceptions.lean` | Lemma 3.2: the common exceptions of the four families |
| `KimKimOh/UniversalityCriteria/Rows12.lean` | Lemma 3.1: the families of rows 1 and 2 |
| `KimKimOh/UniversalityCriteria/Sufficiency.lean` | Sufficiency (§4): a lattice representing a member of every row contains a rank-6 universal one |
| `KimKimOh/UniversalityCriteria/Distinct.lean` | The fourteen classes of Table 1 are distinct |
| `KimKimOh/UniversalityCriteria/Statement.lean` | Statement of *Minimal criteria for 3-universality* |
| `KimKimOh/UniversalityCriteria/Universal.lean` | One lattice for each row: a universal complement |
| `KimKimOh/UniversalityCriteria/Main.lean` | Theorem 1.1, Corollary 4.1 and Proposition 2.2 |
| `KimKimOh/UniversalityCriteria/Criterion2.lean` | The 2-universality criterion |
| `KimKimOh/UniversalityCriteria/Theorems.lean` | Universality criteria: the theorems |
