import KimKimOh.Classification.Indecomp
import KimKimOh.Classification.Statement

/-!
# The candidates for `n = 8` (Oh, Theorem 3.1)

An 8-universal lattice is `I_k ⊥ L'` with no vector of norm one in `L'` (`exists_units_split`). It
represents `I₈`, so `k ≥ 8` (`represents_complement`), and `E₈`, which is additively indecomposable
(`represents_indecomp`) and not represented by any `I_k` (`not_represents_standard_of_even`), so
`E₈ → L'` and `L'` has rank at least 8. In rank 16, `L' ≅ E₈` (`det E₈ = 1`).
-/

namespace KimKimOh

open Matrix GramLattice

set_option maxRecDepth 10000

theorem rootE8_det : rootE8.gram.det = 1 := by
  have h := det_of_ldl (L := rootE8) rfl (by decide +kernel) (by decide +kernel)
  have h1 : (∏ i, ![(2 : ℚ), 2, 3 / 2, 5 / 6, 4 / 5, 3 / 4, 2 / 3, 1 / 2] i) = 1 := by
    simp [Fin.prod_univ_succ]
    norm_num
  exact_mod_cast h.trans h1

theorem rootE8_two : ∀ i, rootE8.gram i i = 2 := by decide +kernel

theorem rootE8_even : ∀ i, Even (rootE8.gram i i) := fun i => by
  rw [rootE8_two]
  exact even_two

/-- The Dynkin diagram of `E₈` is connected (a spanning tree rooted at the branch node). -/
theorem rootE8_connected : GraphConnected rootE8.gram :=
  graphConnected_of_tree _ 3 ![2, 3, 3, 3, 3, 4, 5, 6] ![2, 1, 1, 0, 1, 2, 3, 4]
    (by decide +kernel)

/-- **The candidates for `n = 8`.** -/
theorem Classification.candidates_8 {r : ℕ} (L : GramLattice (Fin r)) (hL : L.IsUniversal 8) :
    16 ≤ r ∧ (r = 16 → ∃ M ∈ Classification.list8, L.Isometric M) := by
  obtain ⟨k, m, L', hkm, hL', hiso⟩ := exists_units_split r L
  have U := hiso.isUniversal_iff.mp hL
  have hk : 8 ≤ k := by
    have h1 := U (by norm_num) (orthogonalSumFin (standardLattice 8) (standardLattice 0))
    exact (represents_complement 8 L' hL' _
        (h1.trans (isometric_orthogonalSumFin _ _).symm.represents)).1
  have hE : L'.Represents rootE8 := by
    rcases represents_indecomp L' hL' rootE8 rootE8_two rootE8_connected
        (U le_rfl rootE8) with h | h
    · exact absurd h (not_represents_standard_of_even rootE8 rootE8_det rootE8_even 0)
    · exact h
  have hm : 8 ≤ m := by simpa using card_le_of_represents hE
  refine ⟨by omega, fun hr => ?_⟩
  obtain rfl : m = 8 := by omega
  obtain rfl : k = 8 := by omega
  have iso' : L'.Isometric rootE8 :=
    isometric_of_represents hE (by rw [rootE8_det]; exact squarefree_one)
  exact ⟨_, List.mem_singleton_self _, hiso.trans ((Isometric.orthogonalSum_right _ iso').trans
    ((isometric_orthogonalSum_comm _ _).trans (isometric_orthogonalSumFin _ _)))⟩

end KimKimOh
