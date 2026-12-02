import KimKimOh.Classification.Candidates4.Exclusions
import KimKimOh.Lambda117

/-!
# The candidates for `n = 4` and `n = 5` (KKO, Proposition 3)

* `candidates_4`: a 4-universal lattice has rank at least 7, and in rank 7 it is `I₇`, `I₆ ⊥ A₁`
  or `I₅ ⊥ A₂`. It is `I₂ ⊥ N` with `N` in `list2` (`complement_universal`), and eight choices of
  `N` are excluded by `Four.Exclusions`.
* `candidates_5`: a 5-universal lattice has rank at least 8, and in rank 8 it is `I₈` or
  `I₇ ⊥ A₁`. It is `I₃ ⊥ N = I₁ ⊥ (I₂ ⊥ N)`, so `I₂ ⊥ N` is 4-universal
  (`isUniversal_of_succ`); `I₆ ⊥ A₂` is not 5-universal (Theorem 1.2(iii),
  `not_isUniversal_I6A2`).
-/

namespace KimKimOh.Classification

open Matrix GramLattice

set_option maxRecDepth 10000

theorem id4_I7 : (orthogonalSumFin (standardLattice 2) (standardLattice 5)).Isometric
    (standardLattice 7) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id4_I6A1 :
    (orthogonalSumFin (standardLattice 2) (diagonalLatticeFin ![1, 1, 1, 1, 2])).Isometric
    (orthogonalSumFin (standardLattice 6) rootA1) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id4_I5A2 :
    (orthogonalSumFin (standardLattice 2) (orthogonalSumFin (standardLattice 3) rootA2)).Isometric
    (orthogonalSumFin (standardLattice 5) rootA2) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id5_I8 : (orthogonalSumFin (standardLattice 3) (standardLattice 5)).Isometric
    (standardLattice 8) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id5_I7A1 :
    (orthogonalSumFin (standardLattice 3) (diagonalLatticeFin ![1, 1, 1, 1, 2])).Isometric
    (orthogonalSumFin (standardLattice 7) rootA1) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id5_I6A2 :
    (orthogonalSumFin (standardLattice 3) (orthogonalSumFin (standardLattice 3) rootA2)).Isometric
    (orthogonalSumFin (standardLattice 6) rootA2) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

/-- If `I₂ ⊥ N` is 4-universal for `N` in `list2`, then `N` is `I₅`, `⟨1,1,1,1,2⟩` or `I₃ ⊥ A₂`. -/
theorem cases_4 {N : GramLattice (Fin 5)} (hN : N ∈ list2)
    (hU : (orthogonalSumFin (standardLattice 2) N).IsUniversal 4) :
    N = standardLattice 5 ∨ N = diagonalLatticeFin ![1, 1, 1, 1, 2] ∨ N =
        orthogonalSumFin (standardLattice 3) rootA2 := by
  simp only [list2, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd (hU (by norm_num) _) not_rep_11113
  · exact absurd (hU (by norm_num) _) not_rep_11122
  · exact absurd (hU (by norm_num) _) not_rep_11123
  · exact Or.inr (Or.inr rfl)
  · exact absurd (hU (by norm_num) _) not_rep_I3_213
  · exact absurd (hU (by norm_num) _) not_rep_112_A2
  · exact absurd (hU (by norm_num) _) not_rep_113_A2
  · exact absurd (hU (by norm_num) _) not_rep_I2_21212
  · exact absurd (hU (by norm_num) _) not_rep_I2_21213

/-- **The candidates for `n = 4`.** -/
theorem candidates_4 {r : ℕ} (L : GramLattice (Fin r)) (hL : L.IsUniversal 4) :
    7 ≤ r ∧ (r = 7 → ∃ M ∈ list4, L.Isometric M) := by
  obtain ⟨m, N, hm, hN, hiso⟩ := complement_universal (by norm_num) L hL
  obtain ⟨h5, hlist⟩ := candidates_2 N hN
  refine ⟨by omega, fun hr => ?_⟩
  obtain ⟨M, hM, hNM⟩ := hlist (by omega)
  obtain rfl : m = 5 := by omega
  have isoM : L.Isometric (orthogonalSumFin (standardLattice 2) M) :=
    hiso.trans ((Isometric.orthogonalSum_right _ hNM).trans (isometric_orthogonalSumFin _ _))
  rcases cases_4 hM (isoM.isUniversal_iff.mp hL) with rfl | rfl | rfl
  · exact ⟨_, by simp [list4], isoM.trans id4_I7⟩
  · exact ⟨_, by simp [list4], isoM.trans id4_I6A1⟩
  · exact ⟨_, by simp [list4], isoM.trans id4_I5A2⟩

/-- **The candidates for `n = 5`.** -/
theorem candidates_5 {r : ℕ} (L : GramLattice (Fin r)) (hL : L.IsUniversal 5) :
    8 ≤ r ∧ (r = 8 → ∃ M ∈ list5, L.Isometric M) := by
  obtain ⟨m, N, hm, hN, hiso⟩ := complement_universal (by norm_num) L hL
  obtain ⟨h5, hlist⟩ := candidates_2 N hN
  refine ⟨by omega, fun hr => ?_⟩
  obtain ⟨M, hM, hNM⟩ := hlist (by omega)
  obtain rfl : m = 5 := by omega
  have isoM : L.Isometric (orthogonalSumFin (standardLattice 3) M) :=
    hiso.trans ((Isometric.orthogonalSum_right _ hNM).trans (isometric_orthogonalSumFin _ _))
  -- `I₃ ⊥ M ≅ I₁ ⊥ (I₂ ⊥ M)`, so `I₂ ⊥ M` is 4-universal
  have iso1 : (orthogonalSumFin (standardLattice 3) M).Isometric
      ((standardLattice 1).orthogonalSum (orthogonalSumFin (standardLattice 2) M)) :=
    (isometric_orthogonalSumFin _ _).symm.trans ((isometric_standard_assoc 1 2 M).symm.trans
      (Isometric.orthogonalSum_right _ (isometric_orthogonalSumFin _ _)))
  have U4 : (orthogonalSumFin (standardLattice 2) M).IsUniversal 4 :=
    isUniversal_of_succ _ ((isoM.trans iso1).isUniversal_iff.mp hL)
  rcases cases_4 hM U4 with rfl | rfl | rfl
  · exact ⟨_, by simp [list5], isoM.trans id5_I8⟩
  · exact ⟨_, by simp [list5], isoM.trans id5_I7A1⟩
  · exfalso
    apply not_isUniversal_I6A2
    have : L.Isometric I6A2 := (isoM.trans id5_I6A2).trans (isometric_orthogonalSumFin _ _).symm
    exact this.isUniversal_iff.mp hL

end KimKimOh.Classification
