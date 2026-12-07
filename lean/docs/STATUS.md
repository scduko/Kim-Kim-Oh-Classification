# Verification status

## What is proven

The formalization proves Theorem 1.2 of the classification manuscript, the classification of
`n`-universal lattices of minimal rank for `2 ≤ n ≤ 8`, and the universality criteria, all without
additional hypotheses. `KimKimOh/Results.lean` restates each headline theorem under its source numbering (`docs/NAMING.md`).

**Theorem 1.2.** The theorem is `KimKimOh.Classification.starredCases` (`KimKimOh/Main.lean`):

```lean
-- namespace KimKimOh.Classification
theorem starredCases : StarredCasesStatement
```

where (`KimKimOh/Statement.lean`)

```lean
-- namespace KimKimOh.Classification
def StarredCasesStatement : Prop :=
  L6.IsUniversal 3 ∧ L9.IsUniversal 3 ∧ ¬ I6A2.IsUniversal 5
```

with `L6 = I₃ ⊥ A₁ ⊥ A₂`, `L9 = I₃ ⊥ A₂ ⊥ ⟨3⟩` and `I6A2 = I₆ ⊥ A₂` (`KimKimOh/Lattices.lean`). A
`GramLattice ι` is an integer matrix indexed by a finite type that is positive definite as a real
matrix; `L.Represents S` means `Xᵀ G_L X = G_S` for an integer matrix `X`; and
`L.IsUniversal n` means that `L` represents every `GramLattice (Fin m)` with `m ≤ n`
(`KimKimOh/GramLattice.lean`). `Completion.theorem_1_2` in `KimKimOh/Results.lean` restates it.
The first release named the theorem and its statement `KimKimOh.mainTheorem` and
`KimKimOh.MainTheorem`; these names remain as deprecated aliases.

The theorem has no hypotheses. The classical results that the manuscript cites for it, the
global part of Lemma 2.1 and the two cases of Theorem 1.1 it uses, are proved here
(`localGlobal_K3`, `localGlobal_K9`, `kko112_universal`, `kko113_universal`), from the genus
representation theorem and the Conway–Sloane mass formula of the vendored QuadFormsKB
(`docs/PROVENANCE.md`).

**The classification for `2 ≤ n ≤ 8`.** In `KimKimOh/Classification/Main.lean`,

```lean
-- namespace KimKimOh.Classification
theorem classification_le_8 : ClassificationLe8Statement
```

where `ClassificationLe8Statement` (`KimKimOh/Classification/Statement.lean`) is the conjunction
of `ClassificationStatement 2 5 list2`, `ClassificationStatement 3 6 list3`, …,
`ClassificationStatement 8 16 list8`. `ClassificationStatement n u list` says that no
`GramLattice (Fin r)` with `r < u` is `n`-universal, and that a `GramLattice (Fin u)` is
`n`-universal exactly when it is isometric to a member of `list`. The lists are those of Kim, Kim
and Oh for `n ≤ 5` and of Oh for `6 ≤ n ≤ 8` (`docs/CLASSIFICATION.md`). Their entries are
pairwise non-isometric, so the classes number 11, 11, 3, 2, 2, 3 and 1
(`Classification.classification_count`). The classical results that the proof uses, among them
Kim–Oh's theorem on `I₉` (`KimOh9.kimOh9`), the class numbers and the genera that Oh's proof
cites for `6 ≤ n ≤ 8`, are proved here as well. The classification's statements, lists and
theorems are in the namespace `KimKimOh.Classification`. `KimKimOh/Results.lean` restates the
classification as `Completion.theorem_1_1` and its parts under the numbers of the papers that
prove them (the index by paper number in `README.md`): `KKO1999.theorem_1` (`n = 2`),
`KKO1999.proposition_3_n3`, `proposition_3_n4` and `proposition_3_n5` (`n = 3, 4, 5`, completed by
Theorem 1.2), `Oh2000.theorem_2_3` and `Oh2000.theorem_2_5` (`E₇ ⊥ I₆` and `E₆ ⊥ I₇` are
6-universal), `Oh2000.theorem_3_1` (`n = 8`), `Oh2000.corollary_3_2` (`E₈ ⊥ I₇` is 7-universal) and
`Oh2000.theorem_3_3` (`n = 7`), and Kim–Oh's theorem as `KimOh1997.proposition_3_1`.

**Universality criteria.** In `KimKimOh/UniversalityCriteria/Theorems.lean`, in the namespace
`KimKimOh.UniversalityCriteria`, `criterion2 : Criterion2Statement` (the six binary tests of Kim,
Kim and Oh form the unique minimal 2-criterion set), `minimalCriteria3 : MinimalCriteria3Statement`
and `exceptionalSets3 : ExceptionalSets3Statement` (Theorem 1.1 and Corollary 5.1 of *Minimal
criteria for 3-universality*), with the statements in
`KimKimOh/UniversalityCriteria/Statement.lean` (`docs/UNIVERSALITY_CRITERIA.md`). The criteria
share the isometry classes `IsometryClass n` of the classification and are defined for every `n`.
`KimKimOh/Results.lean` restates them as `KKO1999.theorem_2`, `Kominers2008.theorem_2`,
`MinimalCriteria.theorem_1_1` and `MinimalCriteria.corollary_4_1`.
The latter retains its original Lean name; it formalizes Corollary 5.1 of the preprint.

## How it is checked

**Full local verification.** Run the Lean and generator commands from `lean/`, the Python
certificate checker from `python/` and the criteria checker from `python/universality_criteria/`.
These directories are at the repository root.

1. **Build.** `lake build` compiles the root module `KimKimOh` and every module it imports: the
   modules of `KimKimOh/` and their dependencies in `QuadFormsKB/`, with warnings treated as
   errors in `KimKimOh/`. Lake builds one module per core at a time, and some kernel checks need
   up to 12 GB each (Verification record); with less memory than that per core,
   `python3 scripts/full_build.py build K`, for `K` from 0 to 6, builds the modules one at a time.
2. **Axiom audits.** `lake env lean scripts/CheckAxiomsMain.lean` fails unless
   `Classification.starredCases` and the main intermediate theorems of Theorem 1.2 depend only on
   `propext`, `Classical.choice` and `Quot.sound`. `scripts/CheckAxiomsClassificationMain.lean`
   does the same for `Classification.classification_le_8`, the parts for `6 ≤ n ≤ 8` and every
   theorem of `KimKimOh/Results.lean`; `scripts/CheckAxiomsClassification.lean` for the part for
   `n ≤ 5`, `Classification.classification_le_5`; `scripts/CheckAxiomsUniversalityCriteria.lean`
   and `scripts/CheckAxiomsUniversalityCriteriaMain.lean` for the criteria; and
   `scripts/CheckAxioms.lean` for the parts of the proof of Theorem 1.2 that do not depend on the
   kernel checks of §4.
3. **Kernel replay.** `python3 scripts/full_build.py replay K`, for `K` from 0 to 6, has the Lean
   kernel check the declarations of every compiled `KimKimOh` module again, independently of the
   elaborator: for each module it runs `lake env lean --run scripts/ReplayModule.lean <module>`,
   which replays the module's declarations in the environment of its imports.
   `lake env leanchecker KimKimOh` does the same for all modules in one process; in the clean-room
   verification it stopped with a segmentation fault (Verification record).
4. **The supplements.** In `python/`,
   `python3 verify_ternary_certificates.py --workers 4` reproduces
   `expected_output/certificate_verification.txt`. In `python/universality_criteria/`,
   `python3 verify_ternary_criteria.py --csv check.csv > check.txt` reproduces
   `expected_output/criteria_verification.txt` in `check.txt` and
   `expected_output/Ternary_criteria_48.csv`, the CSV of the criteria paper, in `check.csv`, both
   byte for byte (`cmp`).
5. **The generators.** Each generator of `scripts/` reproduces the committed Lean data byte for
   byte (`scripts/README.md`), including the first-pass lists written by
   `scripts/firstpass/Heavy.lean` and `RegionEval.lean`, and
   `scripts/universality_criteria/gen_criteria.py --check` replays the checks of the criteria
   certificates in Python and compares its output with the committed `Data.lean`.

**By the workflows.** `.github/workflows/supplement.yml` runs on pull requests and pushes to `main`
that change the supplements, the scripts or the Lean data read from the supplement. It runs the
criteria checker and compares its transcript and its CSV byte for byte with
`python/universality_criteria/expected_output/`, runs the certificate checker against
`python/expected_output/certificate_verification.txt` and checks that
`gen_profiles.py`, `gen_chunkdata.py` and `gen_terminal.py` reproduce the committed Lean files.
`.github/workflows/full.yml`, started by hand, runs the full verification above (the build with
every generated kernel check, the six axiom audits and kernel replay) on GitHub's runners: a hosted
job has at most 6 hours, so it chains jobs, the heavy modules in six parts of about equal cost
(`scripts/full_build.py`), each passing the build on to the next. Seven parallel jobs then replay
the project modules. Each job passes the exact names of its assigned modules to
`scripts/ReplayModule.lean`, which replays their declarations from their imports using the same
kernel operation as the local `leanchecker` command. `.github/workflows/lean.yml` runs on pull
requests and pushes to `main` that change files outside the supplement and documentation. It rejects
`sorry`, `admit`, `native_decide`, `implemented_by`, `axiom` and `@[extern]` in the sources, checks
that the root imports every first-party module (`scripts/full_build.py check`), builds
the modules that do not depend on a generated kernel check (`scripts/ci_modules.py`) with the
QuadFormsKB modules they import, the two that need 8 GB or more and the modules importing them one
at a time, and runs `scripts/CheckAxioms.lean` and `scripts/CheckAxiomsUniversalityCriteria.lean`,
the axiom audits of their main theorems. The generated kernel checks take several CPU-hours, so it
leaves them to `full.yml`.

The axiom audit is what excludes `sorry`, `admit`, added axioms and `native_decide`: each would
appear as an axiom outside the allowlist. The finite computations are propositions proved by
`decide +kernel` on definitions in `KimKimOh/Compute/` and in the generated modules, which the
kernel evaluates, so they add no trust beyond the kernel. Some raise `maxRecDepth` or the heartbeat
limit; these options affect elaboration only. `docs/PAPER_CORRESPONDENCE.md` lists the checks of
Theorem 1.2, `docs/CLASSIFICATION.md` those of the classification and
`docs/UNIVERSALITY_CRITERIA.md` those of the criteria.

## Verification record

**v5.1: incremental verification of `620a018`, December 6, 2026.** This release adds the Python
supplement of *Minimal Criteria for 3-Universality* to the v5 release. Since `6a2528b`, the commit
verified for v5 (below), it adds the paper’s checker and guide in
`python/universality_criteria/`. The `expected_output/` directory holds the reference transcript,
`Ternary_criteria_48.csv`, and the `.gitattributes` file that preserves the CSV’s CRLF line endings.
The release also updates the root README (the two supplements, links and citations),
`python/README.md` (a link), `lean/docs/UNIVERSALITY_CRITERIA.md` (links), this record,
`.github/workflows/supplement.yml` (the criteria checker, with both outputs compared byte for byte)
and the package version in `lean/lakefile.toml` (`5.1.0`). The Lean sources, axiom audits and
generators are identical to v5, as are the classification supplement’s programs, certificates and
expected outputs.

The staged tree at `620a018`, then the head of `release-prep/v5.1-criteria-staged` in the
working repository, was checked by `release/tools/incremental.py` in the clone of
the v5 clean-room run below, from its checkpoint at `6a2528b`, on the same machine and with the same
local build of Mathlib. The checkpoint also records the toolchain, the hash of `lake-manifest.json`
and the Mathlib revision, and none of them changed. The driver logged the branch and the full commit
`620a01840b390cee6563a6c6b52b0875b858d191`, and every check below ran in one run of 26 minutes.

| Check | Result |
| --- | --- |
| The changes since `6a2528b`, before the checkout moved | Accepted: 11 files, of which four are read by the criteria check below (the checker, its two reference outputs and their `.gitattributes`), one is `lean/lakefile.toml`, changed only in its top-level `version` line, and six are documents and a workflow, read by no check. No `.lean` file changed, so no module was rebuilt or replayed. |
| Module coverage, `scripts/full_build.py check` | Passed: each of the 384 first-party modules is imported from the root and assigned to exactly one part of `full_build.py`. |
| `lake build` | Passed: nothing left to build (21,766 jobs); it built no module. |
| The six axiom audits `scripts/CheckAxioms*.lean` | Passed: each of the 144 listed theorems depends on exactly `propext`, `Classical.choice` and `Quot.sound`. |
| `verify_ternary_criteria.py --csv` in `python/universality_criteria/` | Passed: the transcript is identical to `expected_output/criteria_verification.txt` and the CSV to `expected_output/Ternary_criteria_48.csv`, byte for byte: 48 minimal criterion sets, each with six members. |
| `scripts/universality_criteria/gen_criteria.py --check` | Passed: its output is identical to `UniversalityCriteria/Data.lean`. |
| `release/tools/repro_gen.sh`: the criteria checker and every generator of `scripts/`, run on a copy of the tree | Passed: both outputs of the checker are identical to its reference outputs, every regenerated file is identical to the committed one, and every committed file headed `-- Generated by` was written again. The terminal generator used all 18,461 witnesses. |
| The clone after the checks | Unchanged (`git status` clean); the checkpoint advanced to `620a018`. |

The other checks of the v5 record were not rerun, and their results below carry over: the build from
scratch and the kernel replay, since no `.lean` file, toolchain, manifest or dependency changed;
`verify_ternary_certificates.py`, since its program, inputs and reference transcript are identical
to those at `6a2528b`; and the first-pass programs, which did not change.

All changes to the staged release since the run at `620a018` are confined to documentation.
The checker and both reference outputs are identical to the verified files.
The release has 384 modules of `KimKimOh/` and 1,374 of `QuadFormsKB/`.

**v5: clean-room verification of `6a2528b`, November 30, 2026.** The v5 release followed a review of
the staged tree `037196e`. Since `037196e` it added to `KimKimOh/Results.lean` the restatements of
Kim–Kim–Oh's Theorem 1 and of the three parts of their Proposition 3, Oh's Theorems 2.3 and 2.5 (in
place of one combined restatement) and his Corollary 3.2, so that `Results.lean` has 17 theorems,
and added them to `scripts/CheckAxiomsClassificationMain.lean` (144 theorems in the six audits). It
also changed comments in three modules of `Classification/Sufficiency8/` and in
`Genus/E8A2/Defs.lean`, the package version in `lakefile.toml`, `lean.yml` (the check of module
coverage) and documents. No other statement or proof changed, and no generated data, generator or
certificate.

The staged tree at `6a2528b` of the working repository was cloned into an empty directory and
checked on a machine with 4 cores and 15 GB of memory. The network policy of that machine refused
the Mathlib cache host, so `.lake/packages` was linked to a local build of the pinned revisions
(Mathlib `fc4f59e`, as in `lake-manifest.json`). Everything in this repository, including the
vendored QuadFormsKB, was built from scratch, and every check below ran in one uninterrupted run.

| Check | Result |
| --- | --- |
| Module coverage, `scripts/full_build.py check`, before any build | Passed: each of the 384 first-party Lean files, the root `KimKimOh.lean` and those of `KimKimOh/`, is imported from the root and assigned to exactly one part of `full_build.py`. |
| Build of QuadFormsKB and the 156 light modules (`scripts/ci_modules.py --parallel`) | Passed: 21,163 jobs, 59 min, 3.8 CPU-hours, at most 9.8 GB. |
| Build of the 228 other modules, one `lake build` each, at most two at a time, `LEAN_NUM_THREADS=2` | All passed: 8.4 CPU-hours, at most 12.0 GB. Eight modules that need 7 to 12 GB were built alone: the four `Genus/TwoAdic6Checks*`, `Genus/KimOh9D8`, `Genus/ClassNumberOne2/I2L21213`, `Classification/Sufficiency6/E7Forests` and `UniversalityCriteria/CommonExceptions`. The longest, `Genus/TwoAdic6Checks2`, took 42 min and 12.0 GB. |
| `lake build` | Passed: nothing left to build (21,766 jobs). |
| The six axiom audits `scripts/CheckAxioms*.lean` | Passed: each of the 144 listed theorems depends on exactly `propext`, `Classical.choice` and `Quot.sound`. Among them are `Classification.starredCases`, the deprecated alias `KimKimOh.mainTheorem`, `Classification.classification_le_8`, `Classification.classification_le_5`, the three theorems of the criteria and the 17 theorems of `KimKimOh/Results.lean`. |
| Kernel replay, `scripts/ReplayModule.lean` once per module, at most two at a time when the expected peaks fit in 14 GB | All 384 modules replayed, in 9.2 hours summed over the modules, at most 13.0 GB (`KimKimOh.Classification.Sufficiency7.Index2`, 3 min). The longest, `Genus/TwoAdic6Checks2`, took 42 min. No replay ran out of memory. |
| `lake env leanchecker KimKimOh` | Stopped by a segmentation fault (exit code 139) after 42 s, as in the verifications of the previous releases. The replay by module above replaces it. |
| `verify_ternary_certificates.py --workers 4` in `python/` | Passed: the output is identical to `expected_output/certificate_verification.txt`. |
| `scripts/firstpass/Heavy.lean` and `RegionEval.lean`, for 3 and 9 | Passed: the regenerated `heavy{3,9}.txt` and `left{3,9}.txt` of `scripts/firstpass/data/` are identical to the committed files. The region has 534,827 blocks for L₆ and 8,521,181 for L₉ (Table 4), of which 836 and 5,147 fail the whole-block test. `RegionEval.lean 9` took 2 h 5 min. |
| `scripts/universality_criteria/gen_criteria.py --check` | Passed: the Python replay of the checks of the criteria certificates agrees with the committed data, and its output is identical to `UniversalityCriteria/Data.lean`. |
| Every generator of `scripts/`, with the commands of `scripts/README.md`, run on a copy of the tree | Passed: every regenerated file is identical to the committed one, and every committed file headed `-- Generated by` was written again. The terminal generator used all 18,461 witnesses. |

The v5 release, `1a0e250` of the working repository, differed from `6a2528b` only in this record.
It had 384 modules of `KimKimOh/` and 1,374 of `QuadFormsKB/`.

**Earlier clean-room verification, of `983b4ac`.** The release candidate before the review was
staged at `983b4ac` and verified in the same way on November 29–30, 2026. Its results were those
above, with similar times (those in `scripts/module_costs.json`, which `scripts/full_build.py` reads
only to divide the heavy modules among the jobs of `full.yml`, are from that run), except in four
points. It had no check of module coverage, which the driver gained in the review. Its six audits
listed 138 theorems, among them the 11 theorems that `KimKimOh/Results.lean` had then. A restart of
the machine stopped the run once, during the kernel replay; it resumed in the same directory and
kept the steps already passed. And the generator check failed: `scripts/tables/gen_profchecks.py`
still wrote `ProfCheck*.lean` and `ProfChecks.lean`, the names of its 21 modules before the
renaming, so the check found files missing from the tree and the committed `ProfileCheck*.lean` and
`ProfileChecks.lean` were not compared. `a62d6aa` corrected the names; it differed from `983b4ac`
only in that generator and in `scripts/module_costs.json`. The clone was brought forward to
`a62d6aa`. There `lake build` had nothing left to build, the six axiom audits and
`gen_criteria.py --check` passed again with the same output, and the generator check passed. The
check now also fails if a committed file headed `-- Generated by` is not written again; at `983b4ac`
it lists exactly the 21 modules above, and at `a62d6aa` none. The staged tree at `037196e` differed
from `a62d6aa` only in its verification record.

**Declaration names in v5.** The v5 release renamed most of the library’s declarations to follow
`docs/NAMING.md`; the names of the first release remain as deprecated aliases, and the other renamed
names are not kept. Before the renaming, the hashes of the type and of the value of each of the
18,507 constants `KimKimOh.*` were recorded in the sources of the previous staged release (those of
`1b3bb50`) with the modules for `6 ≤ n ≤ 8` added. They were compared afterwards with the same
hashes in the renamed tree, with the renamed names mapped back. 18,398 constants are unchanged. The
others are accounted for by the intended changes. The criteria now share the isometry classes and
the notions of criterion set, compulsory lattice and exceptional set with the classification, for
every `n`: the statements and proofs of the criteria and the classes counted by
`Classification.classification_count` changed type accordingly, and the separate classes of binary
and ternary lattices were removed. Twelve unused lemmas of the part for `6 ≤ n ≤ 8` were removed.
The proof of `ofGram1_bilinearForm` was rewritten. `bracket214` and `rank2_two_of_witnesses` changed
only in the names of auxiliary declarations. 92 constants are new, among them the 11 theorems that
`KimKimOh/Results.lean` had then, `rootLatticeA`, the bracket constructors and the lemmas relating
them to the named lattices.

The kernel checks prove that every block of the region passes the whole-block test or is listed, and
that every listed block passes the last-column test, with a witness for each matrix it leaves. The
lists agree with the manuscript's counts: 836 blocks for `L₆` and 5,147 for `L₉` fail the
whole-block test, 99 and 162 need an enumeration, and 10,905 and 7,556 matrices are tested. This
census comes from the first-pass enumeration and from matching the supplement's records
(`docs/PAPER_CORRESPONDENCE.md`).
