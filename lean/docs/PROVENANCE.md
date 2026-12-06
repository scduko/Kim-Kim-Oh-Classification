# Sources

## The manuscripts and their supplements

The numbering of results, tables, certificates, and equations follows the manuscript by Scott Duke
Kominers on the Kim–Kim–Oh classification for Theorem 1.2, the work of Kim, Kim, and Oh for the
classification (the [classification guide](CLASSIFICATION.md)), and the manuscript *Minimal Criteria
for 3-Universality* for the criteria (the [criteria guide](UNIVERSALITY_CRITERIA.md)). The Lean
docstrings also give the manuscript’s LaTeX labels. The
[correspondence guide](PAPER_CORRESPONDENCE.md) matches the results with their Lean proofs.

The [classification supplement](../../python/README.md) contains the Python search in
`verification/`, the five certificates in `certificates/`, the checker in `audit/`, and the
reference transcripts in `expected_output/`.

The [Python supplement](../../python/universality_criteria/README.md) to
*Minimal Criteria for* $`3`$*-Universality* contains the paper’s checker. It reproduces Table 2 of Appendix A and enumerates
the 48 minimal criterion sets of Theorem 1.1. The
[reference outputs](../../python/universality_criteria/expected_output/) give the transcript and
the list of sets in CSV format.

## Data for the classification paper’s Theorem 1.2

Every datum in the Lean source is checked by the kernel, so none of it has to be trusted. The
generators of `scripts/` write it, and reproduce the committed files byte for byte
(`scripts/README.md`).

- **Local tables** (`KimKimOh/Tables/Data/T{32,33,92,93}.lean`): the accepted residues `ℛ_{j,p}` of
  Appendix A.1 with one witness per orbit, from the dynamic program
  `scripts/tables/witdp.c`. They do not depend on the supplement; the counts agree with Table 3.
- **Profiles and chunk tables** (`Tables/Data/ProfileData.lean`, `Tables/Data/ChunkData.lean`): the
  profiles of Appendix A.2, computed from the supplement’s local tables and profile routines. Its
  Python checker compares the resulting profile counts with
  `certificates/local_progression_steps.tsv`.
- **The first pass** (`KimKimOh/FirstPassChecks/`): the pairs `(a, t)` to enumerate and the blocks
  that fail the whole-block test. These come from the Lean definitions themselves, evaluated by
  `scripts/firstpass/Heavy.lean` and `RegionEval.lean`, whose outputs are committed in
  `scripts/firstpass/data/`. The counts (536 and 1,136 pairs; 836 and 5,147 blocks) are those of
  Certificates 4.2 and 4.3(a).
- **The last-column test** (`Tables/Data/TermTables.lean`, `KimKimOh/Terminal/`): a certificate for
  every block left by the first pass, with its options and witnesses, from the supplement's records
  `audit/coverage.json.gz` and `audit/witnesses.jsonl.gz` (copies of
  `certificates/last_column_bounds.json.gz` and `certificates/representation_witnesses.jsonl.gz`),
  read through the supplement's own checker.

## Data computed for this formalization

- **Binary sources** (`KimKimOh/Local/Rank2Data.lean`, by `scripts/genus/gen_local_binary.py`):
  witnesses modulo 8 and 9 for the local 2-universality of `K₉`.
- **`⟨1, 1, 2⟩ ⊥ A₂`** (`KimKimOh/Genus/Kko112Data.lean`, `Kko112HardData.lean`, by
  `scripts/genus/gen_kko112.py`): local witnesses, and the transfer matrices from `⟨6⟩ ⊥ I₄`
  (Section 4, Lemma 1 of [Kim, Kim, and Oh (1999)](../../README.md#references)).
- **Automorphism groups** (`Genus/K3K9Symbols.lean`, `Genus/Kko112Genus.lean`): the elements of
  `Aut(A₂)`, `Aut(A₂ ⊥ ⟨3⟩)`, `Aut(A₂ ⊥ ⟨2⟩)` and `Aut⟨6⟩`, listed and certified complete by a box
  enumeration.

For the classification for `2 ≤ n ≤ 8` and the criteria (`scripts/README.md`, sections *The
classification* and *Universality criteria*):

- **Class number 1** (`KimKimOh/Genus/ClassNumberOne2/`, `ClassNumberOne3/`, `ClassNumberOneN/`, by
  `scripts/classification/cno2/emit.py`, `cno3/emit6.py` and `cno3/emitn.py`; the cores in
  `Genus/Cores.lean`, by `scripts/classification/cores.py`): for each lattice the local symbols of
  the mass formula, the cores of the Hanke forms with their automorphisms, and the local witness
  tables.
- **2-adic normal forms** (`Genus/TwoAdicData.lean`, `Genus/TwoAdic{4,5,6}*.lean`, by
  `scripts/classification/cno3/gen_twoadic.py`, `cno4/gen4.py` and `cno4/emit.py`): the normal
  forms of ranks 2 to 6 and the tables showing that they cover.
- **Exact representations of the normal forms** (`Genus/List4/`, `Genus/List5/`,
  `Genus/KimOh9Local*.lean`, by `scripts/classification/cno4/emit.py` and `kimoh/emit_i9.py`): the
  witnesses of `scripts/classification/cno4/wit*.json`, found by `cno4/search.py`,
  `cno4/psearch.py` and `cno4/search_I9.py`.
- **The sublattices of type `D₈` of `E₈`** (`Genus/KimOh9Data.lean`, by
  `scripts/classification/kimoh/d8.py`), for Kim–Oh's theorem.
- **Oh's lattices for `6 ≤ n ≤ 8`** (`Classification/ExceptionalData.lean`, by
  `scripts/classification/gen_exceptional.py`): the Gram matrices of `E₆`, `E₇`, `A₆`, `D₇` and
  `A₆77[2 1/7]` with their factorizations, and the data of Oh's arguments for `n = 6, 7`.
- **Local universality of `I₁₀`, `I₁₁`, `I₈ ⊥ A₁` and `A₂ ⊥ I₈` at 2** (`Genus/TwoAdicI/`, by
  `scripts/classification/oh8/gen_two_adic.py`): a witness for each sorted block sum of 2-adic
  pieces, from `oh8/wit7.json.gz`, `oh8/wit8.json.gz`, `oh6/wit6_I8A1.json.gz` and
  `oh7/wit7_A2I8.json.gz`, found by `oh8/search_two_adic.py`, `oh6/search_I8A1.py` and
  `oh7/search_A2I8.py`.
- **The sublattices of `A₂ ⊥ I₈` and of `E₈ ⊥ I₂`** (`Classification/Sufficiency7/A2I8Data.lean`,
  `Classification/Sufficiency7/E7A1Data.lean`, by `scripts/classification/oh7/a2i8_cases.py` and
  `oh7/e7a1.py`): explicit embeddings into `E₇6[1½] ⊥ I₇` and `E₇ ⊥ A₁`.
- **Masses and genera for `6 ≤ n ≤ 8`** (`Genus/A2I7/`, `Genus/A2I8/`, `Genus/E6I2/`,
  `Genus/E7A1/`, `Genus/E8A2/`, `Genus/I8A1/`): the local symbols and the classes of each genus,
  checked by the scripts of `scripts/classification/oh6/`, `oh7/` and `oh8/`.
- **Eight exclusions** (`Classification/Candidates4/Exclusions.lean`, by
  `scripts/classification/gen_exclusions.py`): the certificates of the kernel searches.
- **The criteria certificates** (`UniversalityCriteria/Data.lean`, by
  `scripts/universality_criteria/gen_criteria.py`): for the four families of Lemma 3.2 of
  *Minimal criteria for 3-universality*, a triple for each of 229 patterns and a certificate for
  each of 1,083 matrices. The generator finds these certificates independently of the paper’s
  Python checker and CSV.

## Classical results

The proofs of the following two classical results in the classification manuscript use Jonathan
Hanke’s library QuadFormsKB.

- **Lemma 2.1, global part**: a ternary lattice represented by `K₃ = I₃ ⊥ A₂` or
  `K₉ = I₂ ⊥ A₂ ⊥ ⟨3⟩` over every `ℤ_p` is represented by it. Both genera have one class:
  their masses are `1/576` and `1/192` by the Conway–Sloane mass formula, and the automorphism
  groups have orders `576` and `192`. With the genus representation theorem this gives
  `localGlobal_K3` and `localGlobal_K9` (`KimKimOh/Bridge/LocalGlobal.lean`).
- **Theorem 1.1 for `⟨1, 1, 3⟩ ⊥ A₂` and `⟨1, 1, 2⟩ ⊥ A₂`** (Kim–Kim–Oh): both are 2-universal
  (`kko113_universal`, `kko112_universal`). The first is `K₉` up to isometry. For the second, the
  genus has two classes, `K₂₂` and `K₆ = ⟨6⟩ ⊥ I₄`; the formalization follows the argument in
  Section 4, Lemmas 1–3 of [Kim, Kim, and Oh (1999)](../../README.md#references), with a kernel
  check for the reduced binaries `[a, b, c]` with `a ≤ 72` and `ac - b² ≤ 72a`.

- **The classification for `2 ≤ n ≤ 8`** ([Kim, Kim, and Oh (1999)](../../README.md#references),
  Theorem 1 and Proposition 3, and Oh (2000), Theorems 2.3, 2.5, 3.1 and 3.3 and Corollary 3.2)
  is proved in `Classification.classification_le_8`. Its classical inputs are the same two results of
  QuadFormsKB: every lattice on the lists of class number 1 is proved universal from the genus
  representation theorem, with its class number from the mass formula, and the genera for
  `6 ≤ n ≤ 8` are determined by the mass formula and Kneser's classification of the unimodular
  lattices of rank at most 13.
- **Kim–Oh's theorem** (Kim–Oh 1997, Proposition 3.1): `I₉` represents every senary lattice of
  even determinant (`KimOh9.kimOh9`). It is proved here from the genus of `I₉`, whose two
  classes, `I₉` and `E₈ ⊥ I₁`, QuadFormsKB proves (O'Meara 106:13).

The results used from QuadFormsKB, all proved there:

| Result | QuadFormsKB | Used in |
| --- | --- | --- |
| Genus representation theorem (O'Meara 102:5 over `ℤ`) | `Watson1963.exists_sameGenus_rep` | `Genus/Kko112Genus.lean`, `Genus/KimOh9.lean` |
| Class number 1 gives the local–global principle | `Watson1963.rep_of_encard_le_one` | `Genus/K3K9.lean`, `Genus/ClassNumberOne2/`, `Genus/ClassNumberOne3/`, `Genus/ClassNumberOneN/` |
| Conway–Sloane mass formula | `mass_eq_stdMass_mul_symbols_unconditional`, `pMassOdd`, `pMassTwo` | `Genus/K3K9Symbols.lean`, `Genus/K3K9.lean`, `Genus/Kko112Genus.lean`, `Genus/ClassNumberOne2/`, `Genus/ClassNumberOne3/`, `Genus/ClassNumberOneN/` |
| The classes of a genus from its mass | `genusClasses_eq_of_sum_eq_mass`, `exists_intEquiv_of_sum_eq_mass` | `Genus/K3K9.lean`, `Genus/Kko112Genus.lean`, `Genus/ClassNumberOne2/`, `Genus/ClassNumberOne3/`, `Genus/ClassNumberOneN/` |
| Automorphism counts by certified enumeration | `card_aut_eq_of_cert`, `card_aut_sumI` | `Genus/K3K9Symbols.lean`, `Genus/Kko112Genus.lean`, `Genus/Cores.lean`, `Genus/ClassNumberOne2/`, `Genus/ClassNumberOne3/`, `Genus/ClassNumberOneN/` |
| The genus of `I₉` has two classes (O'Meara 106:13) | `intEquiv_of_sameGenus_sumSq_nine` | `Genus/KimOh9.lean` |
| The genera of `I₁₀` and `I₁₁` (O'Meara 106:13, Kneser's classification of the unimodular lattices of rank at most 13) | `cover_ten`, `cover_eleven` | `Classification/Sufficiency7/E7I8.lean`, `Classification/Sufficiency8.lean` |

## QuadFormsKB

Jonathan Hanke, [*Quadratic forms over number fields in Lean 4 (QuadFormsKB)*](https://github.com/jonhanke/quadratic-forms-lean),
version 0.6.1, upstream commit `43bd018`, Apache License 2.0. The
[repository README](../../README.md#build-and-verification) links to the archived release.
`QuadFormsKB/` holds the modules that this formalization imports, directly or indirectly, ported from Lean 4.35 / Mathlib v4.35.0 to Lean 4.36 / Mathlib v4.36.0.
`QuadFormsKB/PORT.md` describes the changes, and each changed file says so in its first line.
See the [QuadFormsKB license](../QuadFormsKB/LICENSE) and the [repository notice](../../NOTICE).

## Kernel replay

The per-module replay in [`scripts/ReplayModule.lean`](../scripts/ReplayModule.lean) is adapted from
Lean 4.36.0’s `src/LeanChecker.lean`, by Kim Morrison and Sebastian Ullrich, under the Apache
License 2.0.

## The cited literature

- [Kim, Kim, and Oh (1999)](../../README.md#references). Theorem 1.1 of the manuscript draws on
  their Theorem 1 and Proposition 3, formalized here for `2 ≤ n ≤ 5`. Their Section 4 treats the
  two quinary lattices discussed above, and their Theorem 2 is the 2-universality criterion.
- M.-H. Kim, B.-K. Oh, *Representations of positive definite senary integral quadratic forms by
  a sum of squares*, J. Number Theory 63 (1997): Proposition 3.1, for `I₄ ⊥ A₁ ⊥ ⟨3⟩` and
  `I₇ ⊥ A₁`.
- S. D. Kominers, *Uniqueness of the 2-universality criterion*, Note Mat. 28 (2008).
- S. D. Kominers, *Minimal criteria for 3-universality* (manuscript): the criteria for
  3-universality.
- B.-K. Oh, *Universal ℤ-lattices of minimal rank*, Proc. Amer. Math. Soc. 128 (2000), 683–689:
  the minimal rank and the minimal-rank lattices for `6 ≤ n ≤ 8` (Theorems 2.3, 2.5, 3.1 and
  3.3 and Corollary 3.2). The argument for `E₈ ⊥ I₈` repairs a gap in the case `⟨9⟩ ⊥ I₈`.
- O. T. O'Meara, *Introduction to Quadratic Forms*, Classics in Mathematics, Springer, 2000:
  102:5 and 106:13.
- J. H. Conway, N. J. A. Sloane, *Low-dimensional lattices. IV. The mass formula*, Proc. Roy. Soc.
  London Ser. A 419 (1988), 259–286.
