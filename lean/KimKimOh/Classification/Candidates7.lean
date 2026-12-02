import KimKimOh.Classification.Candidates6

/-!
# The candidates for `n = 7` (Oh, Corollary 3.2 and Theorem 3.3)

A 7-universal lattice is `I_k ⊥ L'` with no vector of norm one in `L'`, `k ≥ 7`, and `L' ⊇ E₇`
(`E₇` is additively indecomposable and not in any `I_k`), so `L'` has rank at least 7.

`represents_T7`: if `I_k ⊥ L'` represents `T = A₆77[2 1/7]` (`A₆` with a vector `g` of norm 3
pairing 1 with its second node), then `I_k` represents `T`, or `L'` represents `D₇`, or `L'`
represents `T`. The `A₆` part lies in one summand (`indecomp_sides`), and `g = (a, b)` has
`|a|² + Q(b) = 3` with `Q(b) ≠ 1`:
* `A₆ ⊆ I_k`: `b = 0` gives `T ⊆ I_k`; `Q(b) = 3` makes `g` orthogonal to `A₆`; and `Q(b) = 2`,
  `|a|² = 1` would give a vector `5α₁ + 10α₂ + 8α₃ + 6α₄ + 4α₅ + 2α₆ - 7a` of norm `-21` in `I_k`;
* `A₆ ⊆ L'`: `a = 0` gives `T ⊆ L'`; `|a|² = 3` makes `g` orthogonal to `A₆`; and `|a|² = 1`,
  `Q(b) = 2` gives `A₆` with `b`, which is `D₇`.

* Rank 14: `L' ≅ E₇`, and `I₇ ⊥ E₇` does not represent `T` (`det T = 11`, `det D₇ = 4`).
* Rank 15: `L = I₈ ⊥ E₇`, or `L = I₇ ⊥ L'` with `L'` of rank 8 representing `E₇` and `D₇` (then
  `L' ≅ E₈`, `isometric_E8`) or `E₇` and `T` (then `L' ≅ E₇6[1½]`, `isometric_E7g`).
-/

namespace KimKimOh

open Matrix GramLattice

set_option maxRecDepth 10000

theorem rootE7_two : ∀ i, rootE7.gram i i = 2 := by decide +kernel

theorem rootE7_connected : GraphConnected rootE7.gram :=
  graphConnected_of_tree _ 3 ![2, 3, 3, 3, 3, 4, 5] ![2, 1, 1, 0, 1, 2, 3] (by decide +kernel)

/-- **`A₆77[2 1/7]` in `I_k ⊥ L'`.** -/
theorem represents_T7 {k m : ℕ} (L' : GramLattice (Fin m)) (hL' : ∀ y, L'.quadraticForm y ≠ 1)
    (h : ((standardLattice k).orthogonalSum L').Represents latticeT7) :
    (standardLattice k).Represents latticeT7 ∨ L'.Represents rootD7 ∨ L'.Represents latticeT7 := by
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨a, b, hab⟩ := h
  have hsub : latticeT7.gram.submatrix Fin.castSucc Fin.castSucc = rootA6.gram := by decide +kernel
  have habA : ∀ i j, (standardLattice k).bilinearForm (a (Fin.castSucc i)) (a (Fin.castSucc j)) +
      L'.bilinearForm (b (Fin.castSucc i)) (b (Fin.castSucc j)) = rootA6.gram i j := by
    intro i j
    rw [hab, ← hsub]
    rfl
  have hg := hab (Fin.last 6) (Fin.last 6)
  have hT66 : latticeT7.gram (Fin.last 6) (Fin.last 6) = 3 := by decide +kernel
  have hT16 : latticeT7.gram (Fin.castSucc 1) (Fin.last 6) = 1 := by decide +kernel
  rw [hT66] at hg
  change (standardLattice k).quadraticForm (a (Fin.last 6)) +
      L'.quadraticForm (b (Fin.last 6)) = 3 at hg
  have hqa := (standardLattice k).quadraticForm_nonneg (a (Fin.last 6))
  have hqb := L'.quadraticForm_nonneg (b (Fin.last 6))
  have hb1 := hL' (b (Fin.last 6))
  have h16 := hab (Fin.castSucc 1) (Fin.last 6)
  rw [hT16] at h16
  rcases indecomp_sides L' hL' rootA6_two rootA6_connected _ _ habA with ha0 | hb0
  · -- `A₆ ⊆ L'`
    right
    rcases (show (standardLattice k).quadraticForm (a (Fin.last 6)) = 0 ∨
        (standardLattice k).quadraticForm (a (Fin.last 6)) = 1 ∨
        (standardLattice k).quadraticForm (a (Fin.last 6)) = 3 by omega) with h0 | h1 | h3
    · -- `a = 0`: `T ⊆ L'`
      right
      have hal : a (Fin.last 6) = 0 := ((standardLattice k).quadraticForm_eq_zero_iff).mp h0
      rw [represents_iff_vectors]
      refine ⟨b, fun i j => ?_⟩
      have hai : ∀ i, a i = 0 := fun i => Fin.lastCases hal (fun i => ha0 i) i
      rw [← hab, hai i, hai j, bilinearForm_zero_left, zero_add]
    · -- `|a|² = 1`, `Q(b) = 2`: `D₇ ⊆ L'`
      left
      rw [represents_iff_vectors]
      refine ⟨b, fun i j => ?_⟩
      have hDT1 : rootD7.gram.submatrix Fin.castSucc id =
          latticeT7.gram.submatrix Fin.castSucc id := by
        decide +kernel
      have hDT2 : rootD7.gram.submatrix id Fin.castSucc =
          latticeT7.gram.submatrix id Fin.castSucc := by
        decide +kernel
      have hD66 : rootD7.gram (Fin.last 6) (Fin.last 6) = 2 := by decide +kernel
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [hD66]
          change L'.quadraticForm _ = 2
          omega
        · rw [show rootD7.gram (Fin.last 6) (Fin.castSucc j) =
            latticeT7.gram (Fin.last 6) (Fin.castSucc j) from congrFun
                (congrFun hDT2 (Fin.last 6)) j, ← hab,
            ha0 j, bilinearForm_zero_right, zero_add]
      · rw [show rootD7.gram (Fin.castSucc i) j = latticeT7.gram (Fin.castSucc i) j from
          congrFun (congrFun hDT1 i) j, ← hab, ha0 i, bilinearForm_zero_left, zero_add]
    · -- `|a|² = 3`, `b = 0`: `g ⊥ A₆`
      exfalso
      have hbl : b (Fin.last 6) = 0 := (L'.quadraticForm_eq_zero_iff).mp (by omega)
      rw [ha0 1, hbl, bilinearForm_zero_left, bilinearForm_zero_right, add_zero] at h16
      exact absurd h16 (by norm_num)
  · -- `A₆ ⊆ I_k`
    rcases (show L'.quadraticForm (b (Fin.last 6)) = 0 ∨ L'.quadraticForm (b (Fin.last 6)) = 2 ∨
        L'.quadraticForm (b (Fin.last 6)) = 3 by omega) with h0 | h2 | h3
    · -- `b = 0`: `T ⊆ I_k`
      left
      have hbl : b (Fin.last 6) = 0 := (L'.quadraticForm_eq_zero_iff).mp h0
      rw [represents_iff_vectors]
      refine ⟨a, fun i j => ?_⟩
      have hbi : ∀ i, b i = 0 := fun i => Fin.lastCases hbl (fun i => hb0 i) i
      rw [← hab, hbi i, hbi j, bilinearForm_zero_left, add_zero]
    · -- `Q(b) = 2`: a vector of negative norm in `I_k`
      exfalso
      have hneg := (standardLattice k).quadraticForm_nonneg
        (∑ i, (![-5, -10, -8, -6, -4, -2, 7] : Fin 7 → ℤ) i • a i)
      rw [quadraticForm_sum_smul] at hneg
      have hab' : ∀ i j, (standardLattice k).bilinearForm (a i) (a j) = latticeT7.gram i j -
          if i = Fin.last 6 ∧ j = Fin.last 6 then 2 else 0 := by
        intro i j
        refine Fin.lastCases ?_ (fun i => ?_) i
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · simp only [and_self, ite_true]
            rw [hT66]
            change (standardLattice k).quadraticForm _ = 3 - 2
            omega
          · simp only [Fin.castSucc_ne_last, and_false, ite_false, sub_zero]
            rw [← hab, hb0 j, bilinearForm_zero_right, add_zero]
        · simp only [Fin.castSucc_ne_last, false_and, ite_false, sub_zero]
          rw [← hab, hb0 i, bilinearForm_zero_left, add_zero]
      simp only [hab'] at hneg
      revert hneg
      decide +kernel
    · -- `Q(b) = 3`, `a = 0`: `g ⊥ A₆`
      exfalso
      have hal : a (Fin.last 6) = 0 := ((standardLattice k).quadraticForm_eq_zero_iff).mp (by omega)
      rw [hb0 1, hal, bilinearForm_zero_left, bilinearForm_zero_right, add_zero] at h16
      exact absurd h16 (by norm_num)

theorem not_represents_I7_T7 : ¬ (standardLattice 7).Represents latticeT7 := by
  intro h
  obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents h
  rw [latticeT7_det, show (standardLattice 7).gram.det =
      1 by simp [standardLattice, diagonalLattice]] at hc
  exact sq_ne_of_between (c := c) (n := 11) (m := 3) (by norm_num) (by norm_num) (by norm_num)
    (by omega)

theorem not_represents_E7_D7 : ¬ rootE7.Represents rootD7 := by
  intro h
  obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents h
  rw [latticeD7_det, rootE7_det] at hc
  exact sq_ne_of_between (c := c) (n := 2) (m := 1) (by norm_num) (by norm_num) (by norm_num)
    (by omega)

theorem not_represents_E7_T7 : ¬ rootE7.Represents latticeT7 := by
  intro h
  obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents h
  rw [latticeT7_det, rootE7_det] at hc
  omega

/-- **The candidates for `n = 7`.** -/
theorem Classification.candidates_7 {r : ℕ} (L : GramLattice (Fin r)) (hL : L.IsUniversal 7) :
    15 ≤ r ∧ (r = 15 → ∃ M ∈ Classification.list7, L.Isometric M) := by
  obtain ⟨k, m, L', hkm, hL', hiso⟩ := exists_units_split r L
  have U := hiso.isUniversal_iff.mp hL
  have hk : 7 ≤ k := by
    have h1 := U (by norm_num) (orthogonalSumFin (standardLattice 7) (standardLattice 0))
    exact (represents_complement 7 L' hL' _
        (h1.trans (isometric_orthogonalSumFin _ _).symm.represents)).1
  have hE : L'.Represents rootE7 := by
    rcases represents_indecomp L' hL' rootE7 rootE7_two rootE7_connected
        (U le_rfl rootE7) with h | h
    · exact absurd h not_represents_standard_E7
    · exact h
  have hm : 7 ≤ m := by simpa using card_le_of_represents hE
  have hT := represents_T7 L' hL' (U le_rfl latticeT7)
  have hsq : Squarefree rootE7.gram.det := by rw [rootE7_det]; exact Int.prime_two.squarefree
  have h14 : ¬ (k = 7 ∧ m = 7) := by
    rintro ⟨rfl, rfl⟩
    have iso' : L'.Isometric rootE7 := isometric_of_represents hE hsq
    rcases hT with h | h | h
    · exact not_represents_I7_T7 h
    · exact not_represents_E7_D7 (iso'.symm.represents.trans h)
    · exact not_represents_E7_T7 (iso'.symm.represents.trans h)
  refine ⟨by omega, fun hr => ?_⟩
  rcases (show (k = 8 ∧ m = 7) ∨ (k = 7 ∧ m = 8) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have iso' : L'.Isometric rootE7 := isometric_of_represents hE hsq
    exact ⟨orthogonalSumFin rootE7 (standardLattice 8), by simp [Classification.list7], hiso.trans
      ((Isometric.orthogonalSum_right _ iso').trans ((isometric_orthogonalSum_comm _ _).trans
        (isometric_orthogonalSumFin _ _)))⟩
  · rcases hT with h | h | h
    · exact absurd h not_represents_I7_T7
    · have iso' := isometric_E8 L' hE h
      exact ⟨orthogonalSumFin rootE8 (standardLattice 7), by simp [Classification.list7], hiso.trans
        ((Isometric.orthogonalSum_right _ iso').trans ((isometric_orthogonalSum_comm _ _).trans
          (isometric_orthogonalSumFin _ _)))⟩
    · have iso' := isometric_E7g L' hL' hE h
      exact ⟨orthogonalSumFin gluedE7 (standardLattice 7),
        by simp [Classification.list7], hiso.trans
        ((Isometric.orthogonalSum_right _ iso').trans ((isometric_orthogonalSum_comm _ _).trans
          (isometric_orthogonalSumFin _ _)))⟩

end KimKimOh
