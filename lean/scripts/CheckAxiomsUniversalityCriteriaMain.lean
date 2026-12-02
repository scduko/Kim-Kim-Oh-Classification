import KimKimOh.AxiomAudit
import KimKimOh.UniversalityCriteria.Theorems

/-!
# Axiom check for the universality criteria, without hypotheses

`lake env lean scripts/CheckAxiomsUniversalityCriteriaMain.lean`, after
`lake build KimKimOh.UniversalityCriteria.Theorems` (which needs the kernel checks of Theorem 1.2
and the classification).
-/

#assert_standard_axioms KimKimOh.UniversalityCriteria.criterion2
#assert_standard_axioms KimKimOh.UniversalityCriteria.minimalCriteria3
#assert_standard_axioms KimKimOh.UniversalityCriteria.exceptionalSets3
#assert_standard_axioms KimKimOh.UniversalityCriteria.isUniversal_3_iff_lift
#assert_standard_axioms KimKimOh.UniversalityCriteria.unitLifts_criterion
#assert_standard_axioms KimKimOh.UniversalityCriteria.criterion2_sufficiency
