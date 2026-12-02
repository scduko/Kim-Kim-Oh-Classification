import KimKimOh.AxiomAudit
import KimKimOh.Results

/-!
# Axiom check for the classification for `2 ≤ n ≤ 8` and the index of results

Run after building the root `KimKimOh`: `lake env lean scripts/CheckAxiomsClassificationMain.lean`.
It needs the modules for `n = 6, 7, 8` (`Classification/Sufficiency6/`,
`Classification/Sufficiency7/`, `Classification/Sufficiency8/` and their genera) and the kernel
checks of Theorem 1.2, several CPU-hours, so CI does not run it; the full verification workflow
(`full.yml`) does. The last lines check every theorem of `KimKimOh/Results.lean`.
-/

#assert_standard_axioms KimKimOh.Classification.classification_le_8
#assert_standard_axioms KimKimOh.Classification.classification_6
#assert_standard_axioms KimKimOh.Classification.classification_7
#assert_standard_axioms KimKimOh.Classification.classification_8
#assert_standard_axioms KimKimOh.Classification.classification_count
#assert_standard_axioms KimKimOh.Classification.list6_pairwise
#assert_standard_axioms KimKimOh.Classification.list7_pairwise
#assert_standard_axioms KimKimOh.Classification.list8_pairwise
#assert_standard_axioms KimKimOh.Classification.isUniversal_list7
#assert_standard_axioms KimKimOh.Classification.candidates_6
#assert_standard_axioms KimKimOh.Classification.candidates_7
#assert_standard_axioms KimKimOh.Classification.candidates_8
#assert_standard_axioms KimKimOh.Classification.Sufficiency6.isUniversal_E6I7
#assert_standard_axioms KimKimOh.Classification.Sufficiency6.isUniversal_E7I6
#assert_standard_axioms KimKimOh.Classification.Sufficiency7.isUniversal_E7I8
#assert_standard_axioms KimKimOh.Classification.Sufficiency7.isUniversal_E7gI7
#assert_standard_axioms KimKimOh.Classification.Sufficiency8.isUniversal_E8I8
#assert_standard_axioms KimKimOh.Classification.Sufficiency8.isUniversal_E8I7
#assert_standard_axioms KimKimOh.rootLatticeA_eq_rootA6

#assert_standard_axioms KimKimOh.Completion.theorem_1_1
#assert_standard_axioms KimKimOh.Completion.theorem_1_2
#assert_standard_axioms KimKimOh.MinimalCriteria.theorem_1_1
#assert_standard_axioms KimKimOh.MinimalCriteria.corollary_4_1
#assert_standard_axioms KimKimOh.KKO1999.theorem_1
#assert_standard_axioms KimKimOh.KKO1999.theorem_2
#assert_standard_axioms KimKimOh.KKO1999.proposition_3_n3
#assert_standard_axioms KimKimOh.KKO1999.proposition_3_n4
#assert_standard_axioms KimKimOh.KKO1999.proposition_3_n5
#assert_standard_axioms KimKimOh.KKO1999.proposition_3
#assert_standard_axioms KimKimOh.Kominers2008.theorem_2
#assert_standard_axioms KimKimOh.Oh2000.theorem_2_3
#assert_standard_axioms KimKimOh.Oh2000.theorem_2_5
#assert_standard_axioms KimKimOh.Oh2000.corollary_3_2
#assert_standard_axioms KimKimOh.Oh2000.theorem_3_3
#assert_standard_axioms KimKimOh.Oh2000.theorem_3_1
#assert_standard_axioms KimKimOh.KimOh1997.proposition_3_1
