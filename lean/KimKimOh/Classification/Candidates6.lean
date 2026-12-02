import KimKimOh.Classification.Unique
import KimKimOh.Classification.Statement
import KimKimOh.RootLattices

/-!
# The candidates for `n = 6` (Oh, §2)

A 6-universal lattice is `I_k ⊥ L'` with no vector of norm one in `L'`. It represents `I₆`, so
`k ≥ 6`, and `E₆`, which is additively indecomposable and not in any `I_k`
(`not_represents_standard_E6`), so `L' ⊇ E₆` has rank at least 6.

* Rank 12: `L' ≅ E₆` (`det E₆ = 3` is squarefree), and `I₆ ⊥ E₆` does not represent `A₆`: it would
  lie in `I₆` or in `E₆`, of the same rank, but `det A₆ = 7` is neither a square nor three times
  one.
* Rank 13: `L = I₇ ⊥ E₆`, or `L = I₆ ⊥ L'` with `L'` of rank 7 representing `E₆` and `A₆`, which
  is `E₇` (`isometric_E7`).
-/

namespace KimKimOh

open Matrix GramLattice

set_option maxRecDepth 10000

theorem rootE6_two : ∀ i, rootE6.gram i i = 2 := by decide +kernel
theorem rootA6_two : ∀ i, rootA6.gram i i = 2 := by decide +kernel

/-- Oh's `A₆` is the root lattice `A₆` (`KimKimOh/RootLattices.lean`). -/
theorem rootLatticeA_eq_rootA6 : rootLatticeA 6 = rootA6 :=
  GramLattice.ext (by rw [rootLatticeA_gram]; decide +kernel)

theorem rootE6_connected : GraphConnected rootE6.gram :=
  graphConnected_of_tree _ 3 ![2, 3, 3, 3, 3, 4] ![2, 1, 1, 0, 1, 2] (by decide +kernel)

theorem not_represents_I6_A6 : ¬ (standardLattice 6).Represents rootA6 := by
  intro h
  obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents h
  rw [rootA6_det, show (standardLattice 6).gram.det =
      1 by simp [standardLattice, diagonalLattice]] at hc
  exact sq_ne_of_between (c := c) (n := 7) (m := 2) (by norm_num) (by norm_num) (by norm_num)
    (by omega)

theorem not_represents_E6_A6 : ¬ rootE6.Represents rootA6 := by
  intro h
  obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents h
  rw [rootA6_det, rootE6_det] at hc
  omega

/-- **The candidates for `n = 6`.** -/
theorem Classification.candidates_6 {r : ℕ} (L : GramLattice (Fin r)) (hL : L.IsUniversal 6) :
    13 ≤ r ∧ (r = 13 → ∃ M ∈ Classification.list6, L.Isometric M) := by
  obtain ⟨k, m, L', hkm, hL', hiso⟩ := exists_units_split r L
  have U := hiso.isUniversal_iff.mp hL
  have hk : 6 ≤ k := by
    have h1 := U (by norm_num) (orthogonalSumFin (standardLattice 6) (standardLattice 0))
    exact (represents_complement 6 L' hL' _
        (h1.trans (isometric_orthogonalSumFin _ _).symm.represents)).1
  have hE : L'.Represents rootE6 := by
    rcases represents_indecomp L' hL' rootE6 rootE6_two rootE6_connected
        (U le_rfl rootE6) with h | h
    · exact absurd h not_represents_standard_E6
    · exact h
  have hm : 6 ≤ m := by simpa using card_le_of_represents hE
  have hA := represents_indecomp L' hL' rootA6 rootA6_two rootA6_connected (U le_rfl rootA6)
  have hsq : Squarefree rootE6.gram.det := by rw [rootE6_det]; exact Int.prime_three.squarefree
  have h12 : ¬ (k = 6 ∧ m = 6) := by
    rintro ⟨rfl, rfl⟩
    have iso' : L'.Isometric rootE6 := isometric_of_represents hE hsq
    rcases hA with h | h
    · exact not_represents_I6_A6 h
    · exact not_represents_E6_A6 (iso'.symm.represents.trans h)
  refine ⟨by omega, fun hr => ?_⟩
  rcases (show (k = 7 ∧ m = 6) ∨ (k = 6 ∧ m = 7) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have iso' : L'.Isometric rootE6 := isometric_of_represents hE hsq
    exact ⟨orthogonalSumFin rootE6 (standardLattice 7), by simp [Classification.list6], hiso.trans
      ((Isometric.orthogonalSum_right _ iso').trans ((isometric_orthogonalSum_comm _ _).trans
        (isometric_orthogonalSumFin _ _)))⟩
  · have iso' := isometric_E7 L' hE (hA.resolve_left not_represents_I6_A6)
    exact ⟨orthogonalSumFin rootE7 (standardLattice 6), by simp [Classification.list6], hiso.trans
      ((Isometric.orthogonalSum_right _ iso').trans ((isometric_orthogonalSum_comm _ _).trans
        (isometric_orthogonalSumFin _ _)))⟩

end KimKimOh
