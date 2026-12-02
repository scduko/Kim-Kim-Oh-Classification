import KimKimOh.Classification.Sufficiency7.Hard7
import KimKimOh.Classification.Sufficiency7.E7I8
import KimKimOh.Classification.Candidates7
import KimKimOh.Classification.Sufficiency

/-!
# The classification for `n = 7` (Oh, Theorem 3.3)

The three lattices of `Classification.list7` are 7-universal: `E₈ ⊥ I₇` (Oh, Corollary 3.2;
`Sufficiency8.isUniversal_E8I7`), `E₇ ⊥ I₈` (`Sufficiency7.isUniversal_E7I8`) and `E₇g ⊥ I₇`
(`Sufficiency7.isUniversal_E7gI7`). With the candidates (`Classification.candidates_7`) this gives
`Classification.classification_7`.
-/

namespace KimKimOh.Classification

open Sufficiency7

/-- **Oh, Theorem 3.3: the three lattices of `list7` are 7-universal.** -/
theorem isUniversal_list7 : ∀ M ∈ list7, M.IsUniversal 7 := by
  intro M hM
  simp only [list7, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl
  · exact Sufficiency8.isUniversal_E8I7
  · exact isUniversal_E7I8
  · exact isUniversal_E7gI7

/-- **The classification for `n = 7`** (Oh, Theorem 3.3), without hypotheses: no lattice of rank at
most 14 is 7-universal, and a lattice of rank 15 is 7-universal if and only if it is isometric to
`E₈ ⊥ I₇`, `E₇ ⊥ I₈` or `E₇g ⊥ I₇`. -/
theorem classification_7 : ClassificationStatement 7 15 list7 :=
  classificationStatement_of candidates_7 isUniversal_list7

end KimKimOh.Classification
