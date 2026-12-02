import KimKimOh.AxiomAudit
import KimKimOh.Classification.Sufficiency

/-!
# Axiom check for the classification for `2 ≤ n ≤ 5`

Run after building `KimKimOh.Classification.Sufficiency`:
`lake env lean scripts/CheckAxiomsClassification.lean`. It needs the class number 1 and local
universality modules (`Genus/ClassNumberOne2/`, `Genus/ClassNumberOne3/`,
`Genus/ClassNumberOneN/`, `Genus/List4/`, `Genus/List5/`) and Kim–Oh's theorem, so the workflow
run on each push does not run it; the full verification workflow (`full.yml`) does, after building
every module. The classification's theorems are in the namespace `KimKimOh.Classification`.
-/

#assert_standard_axioms KimKimOh.Classification.classification_le_5
#assert_standard_axioms KimKimOh.Classification.classification_2
#assert_standard_axioms KimKimOh.Classification.classification_3
#assert_standard_axioms KimKimOh.Classification.classification_4
#assert_standard_axioms KimKimOh.Classification.classification_5
#assert_standard_axioms KimKimOh.Classification.list2_pairwise
#assert_standard_axioms KimKimOh.Classification.list3_pairwise
#assert_standard_axioms KimKimOh.Classification.list4_pairwise
#assert_standard_axioms KimKimOh.Classification.list5_pairwise
#assert_standard_axioms KimKimOh.Classification.isUniversal_list3
#assert_standard_axioms KimKimOh.Classification.isUniversal_list5
#assert_standard_axioms KimKimOh.KimOh9.kimOh9
