import KimKimOh.AxiomAudit
import KimKimOh.Main

/-!
# Axiom check for the headline theorem

Run locally after a full build: `lake env lean scripts/CheckAxiomsMain.lean`. It needs the kernel
checks of §4 (`FirstPassChecks`, `Terminal`), several CPU-hours, so the workflow run on each push
does not run it; the full verification workflow (`full.yml`) does, after building every module.

The names of the first release (`v4`), `KimKimOh.mainTheorem` and `KimKimOh.MainTheorem`, remain
as deprecated aliases of `KimKimOh.Classification.starredCases` and
`KimKimOh.Classification.StarredCasesStatement`; the last lines check that they resolve to the same
theorem and the same statement.
-/

#assert_standard_axioms KimKimOh.Classification.starredCases
#assert_standard_axioms KimKimOh.kko112_universal
#assert_standard_axioms KimKimOh.kko113_universal
#assert_standard_axioms KimKimOh.minTwo6
#assert_standard_axioms KimKimOh.minTwo9
#assert_standard_axioms KimKimOh.starredCases_of_minTwo
#assert_standard_axioms KimKimOh.minTwo_of_checks
#assert_standard_axioms KimKimOh.termOK_sound
#assert_standard_axioms KimKimOh.exists_normal
#assert_standard_axioms KimKimOh.region_cover
#assert_standard_axioms KimKimOh.blockOK_sound
#assert_standard_axioms KimKimOh.termAll3
#assert_standard_axioms KimKimOh.termAll9
#assert_standard_axioms KimKimOh.enum3_all
#assert_standard_axioms KimKimOh.enum9_all

set_option linter.deprecated false in
#assert_standard_axioms KimKimOh.mainTheorem
set_option linter.deprecated false in
example : KimKimOh.MainTheorem = KimKimOh.Classification.StarredCasesStatement := rfl
set_option linter.deprecated false in
example : (KimKimOh.mainTheorem : KimKimOh.MainTheorem) =
    KimKimOh.Classification.starredCases := rfl
