import KimKimOh.Classification.Units

/-!
# Reduction to `n = 2` (KKO, Proposition 3)

* `complement_universal`: an `n`-universal lattice (`n ≥ 2`) is `I_{n-2} ⊥ N` with `N`
  2-universal. Write `L ≅ I_k ⊥ L'` with no norm 1 in `L'`; for every lattice `S` of rank at most
  two, `L` represents `I_{n-2} ⊥ S`, and the images of the unit vectors are coordinate vectors
  (`represents_complement`), so `N = I_{k-(n-2)} ⊥ L'` represents `S`.
* `Classification.candidates_3`: a 3-universal lattice has rank at least 6, and in rank 6 it
  is `⟨1⟩ ⊥ M` for some `M` in `Classification.list2`.
* `isUniversal_of_succ`: if `K ⊥ ⟨1⟩` is `(n+1)`-universal, then `K` is `n`-universal.

Shared facts used here and later: a unit cancels from a representation (`represents_cancel_unit`)
and from an isometry (`isometric_of_lift`); two lattices of the same rank that represent each other
are isometric (`Represents.antisymm`); isometric lattices have the same determinant
(`Isometric.det_eq`), and the determinants of the blocks (`det_orthogonalSumFin`, …).
-/

namespace KimKimOh

open Matrix GramLattice

/-- `I_a ⊥ (I_b ⊥ L) ≅ I_{a+b} ⊥ L`. -/
theorem isometric_standard_assoc {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : ℕ)
    (L : GramLattice κ) :
    ((standardLattice a).orthogonalSum ((standardLattice b).orthogonalSum L)).Isometric
      ((standardLattice (a + b)).orthogonalSum L) :=
  (isometric_orthogonalSum_assoc _ _ _).symm.trans
      ((isometric_standard_add a b).orthogonalSum_left L)

/-! ### Cancelling a unit -/

/-- **Cancelling a unit.** If `⟨1⟩ ⊥ L` represents `⟨1⟩ ⊥ S`, then `L` represents `S`: write
`L ≅ I_k ⊥ L'` with no norm 1 in `L'`; the unit of `⟨1⟩ ⊥ S` goes to a coordinate vector
(`represents_complement`). -/
theorem represents_cancel_unit {r : ℕ} (L : GramLattice (Fin r)) {κ : Type*} [Fintype κ]
    [DecidableEq κ]
    (S : GramLattice κ) (h : ((standardLattice 1).orthogonalSum L).Represents
    ((standardLattice 1).orthogonalSum S)) :
    L.Represents S := by
  obtain ⟨k, m', L', hkm, hL', hiso⟩ := exists_units_split r L
  have hiso' : ((standardLattice 1).orthogonalSum L).Isometric
      ((standardLattice (1 + k)).orthogonalSum L') :=
    (Isometric.orthogonalSum_right _ hiso).trans (isometric_standard_assoc 1 k L')
  obtain ⟨-, h3⟩ := represents_complement 1 L' hL' S (hiso'.symm.represents.trans h)
  rw [show 1 + k - 1 = k by omega] at h3
  exact hiso.represents.trans h3

/-- Two lattices of the same rank that represent each other are isometric. -/
theorem GramLattice.Represents.antisymm {n : ℕ} {L M : GramLattice (Fin n)} (h1 : L.Represents M)
    (h2 : M.Represents L) : L.Isometric M := by
  obtain ⟨X, hX⟩ := h1
  obtain ⟨Y, hY⟩ := h2
  have hL := L.gram_det_pos
  have e1 : M.gram.det = X.det * X.det * L.gram.det := by
    rw [← hX, det_mul, det_mul, det_transpose]
    ring
  have e2 : L.gram.det = Y.det * Y.det * M.gram.det := by
    rw [← hY, det_mul, det_mul, det_transpose]
    ring
  have h3 : L.gram.det * (X.det * X.det * (Y.det * Y.det)) = L.gram.det * 1 := by
    linear_combination (-1 : ℤ) * e2 - (Y.det * Y.det) * e1
  have h4 : X.det * X.det * (Y.det * Y.det) = 1 := mul_left_cancel₀ hL.ne' h3
  have hx : X.det * X.det = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with h | h
    · exact h
    · exact absurd (mul_self_nonneg X.det) (by rw [h]; norm_num)
  refine ⟨X, hX, X.det • X.adjugate, ?_⟩
  rw [Matrix.mul_smul, mul_adjugate, smul_smul, hx, one_smul]

/-- **Cancelling a unit from an isometry.** If `⟨1⟩ ⊥ S ≅ ⟨1⟩ ⊥ B`, then `S ≅ B`. -/
theorem isometric_of_lift {n : ℕ} {S B : GramLattice (Fin n)}
    (h : (orthogonalSumFin (standardLattice 1) S).Isometric
    (orthogonalSumFin (standardLattice 1) B)) : S.Isometric B := by
  have h' : ((standardLattice 1).orthogonalSum S).Isometric ((standardLattice 1).orthogonalSum B) :=
    ((isometric_orthogonalSumFin _ S).trans h).trans (isometric_orthogonalSumFin _ B).symm
  exact (represents_cancel_unit S B h'.represents).antisymm
      (represents_cancel_unit B S h'.symm.represents)

/-- `S ≅ B` gives `⟨1⟩ ⊥ S ≅ ⟨1⟩ ⊥ B`. -/
theorem orthogonalSumFin_unit_isometric {n : ℕ} {S B : GramLattice (Fin n)} (h : S.Isometric B) :
    (orthogonalSumFin (standardLattice 1) S).Isometric (orthogonalSumFin (standardLattice 1) B) :=
  (isometric_orthogonalSumFin _ S).symm.trans
      ((Isometric.orthogonalSum_right _ h).trans (isometric_orthogonalSumFin _ B))

/-! ### Determinants -/

/-- Isometric lattices have the same determinant. -/
theorem GramLattice.Isometric.det_eq {n : ℕ} {L M : GramLattice (Fin n)} (h : L.Isometric M) :
    M.gram.det = L.gram.det := by
  obtain ⟨X, hX, Y, hXY⟩ := h
  have hdet : X.det * Y.det = 1 := by rw [← det_mul, hXY, det_one]
  have hX1 : X.det * X.det = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h <;> rw [h] <;> norm_num
  rw [← hX, det_mul, det_mul, det_transpose]
  linear_combination L.gram.det * hX1

theorem det_orthogonalSumFin {a b : ℕ} (L : GramLattice (Fin a)) (M : GramLattice (Fin b)) :
    (orthogonalSumFin L M).gram.det = L.gram.det * M.gram.det := by
  simp only [orthogonalSumFin, reindex_gram, orthogonalSum_gram]
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem det_standardLattice (k : ℕ) : (standardLattice k).gram.det = 1 := by
  simp [standardLattice, diagonalLattice]

theorem det_diagonalLatticeFin {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, 0 < d i) :
    (diagonalLatticeFin d hd).gram.det = ∏ i, d i := by
  simp [diagonalLatticeFin, diagonalLattice]

theorem det_rootA1 : rootA1.gram.det = 2 := by
  simp [rootA1, diagonalLattice]

theorem det_rootA2 : rootA2.gram.det = 3 := by
  rw [det_fin_two]
  rfl

theorem det_bracket213 : bracket213.gram.det = 5 := by
  rw [det_fin_two]
  rfl

theorem det_bracket21212 : bracket21212.gram.det = 4 := by
  rw [det_fin_three]
  rfl

theorem det_bracket21213 : bracket21213.gram.det = 7 := by
  rw [det_fin_three]
  rfl

/-- **An `n`-universal lattice is `I_{n-2} ⊥ N` with `N` 2-universal.** -/
theorem complement_universal {n r : ℕ} (hn : 2 ≤ n) (L : GramLattice (Fin r))
    (hL : L.IsUniversal n) : ∃ (m : ℕ) (N : GramLattice (Fin m)), (n - 2) + m = r ∧
      N.IsUniversal 2 ∧ L.Isometric ((standardLattice (n - 2)).orthogonalSum N) := by
  obtain ⟨k, m', L', hkm, hL', hiso⟩ := exists_units_split r L
  have U := hiso.isUniversal_iff.mp hL
  -- `I_{n-2} ⊥ S` is represented for `S` of rank at most 2
  have key : ∀ {s : ℕ}, s ≤ 2 → ∀ S : GramLattice (Fin s),
      n - 2 ≤ k ∧ ((standardLattice (k - (n - 2))).orthogonalSum L').Represents S := by
    intro s hs S
    have h1 := U (show n - 2 + s ≤ n by omega) (orthogonalSumFin (standardLattice (n - 2)) S)
    have h2 := h1.trans (isometric_orthogonalSumFin (standardLattice (n - 2)) S).symm.represents
    exact represents_complement (n - 2) L' hL' S h2
  have hk : n - 2 ≤ k := (key (le_refl 2) (standardLattice 2)).1
  refine ⟨k - (n - 2) + m', (orthogonalSumFin (standardLattice (k - (n - 2))) L'), by omega,
    fun s hs S => (isometric_orthogonalSumFin _ _).symm.represents.trans (key hs S).2, ?_⟩
  refine hiso.trans ?_
  have e : k = n - 2 + (k - (n - 2)) := by omega
  have h3 : ((standardLattice k).orthogonalSum L').Isometric
      ((standardLattice (n - 2)).orthogonalSum
      ((standardLattice (k - (n - 2))).orthogonalSum L')) := by
    have := (isometric_standard_assoc (n - 2) (k - (n - 2)) L').symm
    rw [← e] at this
    exact this
  exact h3.trans (Isometric.orthogonalSum_right _ (isometric_orthogonalSumFin _ _))

namespace Classification

/-- **The candidates for `n = 3`** (KKO, Proposition 3). -/
theorem candidates_3 {r : ℕ} (L : GramLattice (Fin r)) (hL : L.IsUniversal 3) :
    6 ≤ r ∧ (r = 6 → ∃ M ∈ list3, L.Isometric M) := by
  obtain ⟨m, N, hm, hN, hiso⟩ := complement_universal (by norm_num) L hL
  obtain ⟨h5, hlist⟩ := candidates_2 N hN
  refine ⟨by omega, fun hr => ?_⟩
  obtain ⟨M, hM, hNM⟩ := hlist (by omega)
  have hm5 : m = 5 := by omega
  subst hm5
  refine ⟨orthogonalSumFin (standardLattice 1) M, List.mem_map.mpr ⟨M, hM, rfl⟩, ?_⟩
  exact hiso.trans ((Isometric.orthogonalSum_right _ hNM).trans (isometric_orthogonalSumFin _ _))

end Classification

/-- **If `K ⊥ ⟨1⟩` is `(n+1)`-universal, then `K` is `n`-universal.** -/
theorem isUniversal_of_succ {n r : ℕ} (K : GramLattice (Fin r))
    (h : ((standardLattice 1).orthogonalSum K).IsUniversal (n + 1)) :
    K.IsUniversal n := fun s hs S =>
  represents_cancel_unit K S ((h (show 1 + s ≤ n + 1 by omega)
    (orthogonalSumFin (standardLattice 1) S)).trans
    (isometric_orthogonalSumFin (standardLattice 1) S).symm.represents)

end KimKimOh
