import KimKimOh.Classification.Candidates2

/-!
# Unit vectors

* `exists_units_split`: every lattice is `I_k ⊥ L'` with no vector of norm 1 in `L'`.
* `represents_complement_one`: if `I_k ⊥ L'` (no norm 1 in `L'`) represents `I₁ ⊥ S`, then `k ≥ 1`
  and `I_{k-1} ⊥ L'` represents `S`: the image of the unit vector is `±eᵢ`, and the images of the
  basis of `S` vanish in coordinate `i`.
* `represents_complement`: the same for `I_j ⊥ S`.
-/

namespace KimKimOh

open Matrix GramLattice

/-- `I₀ ⊥ L ≅ L`. -/
theorem isometric_standard_zero {m : ℕ} (L : GramLattice (Fin m)) :
    L.Isometric ((standardLattice 0).orthogonalSum L) :=
  isometric_of_submatrix _ _ (Equiv.emptySum (Fin 0) (Fin m)) (by
    ext i j
    rcases i with i | i
    · exact i.elim0
    rcases j with j | j
    · exact j.elim0
    rfl)

/-- **Every lattice is `I_k ⊥ L'` with no vector of norm 1 in `L'`.** -/
theorem exists_units_split (r : ℕ) : ∀ (L : GramLattice (Fin r)),
    ∃ (k m : ℕ) (L' : GramLattice (Fin m)), k + m = r ∧ (∀ y, L'.quadraticForm y ≠ 1) ∧
      L.Isometric ((standardLattice k).orthogonalSum L') := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro L
    by_cases h : ∃ y, L.quadraticForm y = 1
    · obtain ⟨y, hy⟩ := h
      obtain ⟨m₁, L₁, hc₁, hiso₁⟩ := split_unit L hy
      simp only [Fintype.card_fin] at hc₁
      obtain ⟨k, m, L', hkm, hL', hiso⟩ := ih m₁ (by omega) L₁
      refine ⟨1 + k, m, L', by omega, hL', ?_⟩
      refine hiso₁.trans ((Isometric.orthogonalSum_right _ hiso).trans ?_)
      exact (isometric_orthogonalSum_assoc _ _ _).symm.trans
          ((isometric_standard_add 1 k).orthogonalSum_left L')
    · push Not at h
      exact ⟨0, r, L, by omega, h, isometric_standard_zero L⟩

/-- A vector of `ℤᵏ` with `Σ vᵢ² = 1` is `±eᵢ`. -/
theorem eq_single_of_sum_sq {k : ℕ} (v : Fin k → ℤ) (h : ∑ a, v a ^ 2 = 1) :
    ∃ i, (v i = 1 ∨ v i = -1) ∧ ∀ a, a ≠ i → v a = 0 := by
  have hne : ∃ i, v i ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [h0] at h
  obtain ⟨i, hi⟩ := hne
  have hsplit := Finset.add_sum_erase Finset.univ (fun a => v a ^ 2) (Finset.mem_univ i)
  have hrest : 0 ≤ ∑ a ∈ Finset.univ.erase i, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hi1 : 1 ≤ v i ^ 2 := by
    have := pow_ne_zero 2 hi
    have := sq_nonneg (v i)
    omega
  have hvi : v i ^ 2 = 1 := by linarith
  have hzero : ∑ a ∈ Finset.univ.erase i, v a ^ 2 = 0 := by linarith
  refine ⟨i, ?_, fun a ha => ?_⟩
  · have : (v i - 1) * (v i + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (v a))).mp hzero a
      (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- **The complement of a unit vector.** -/
theorem represents_complement_one {k m : ℕ} (L' : GramLattice (Fin m))
    (hL' : ∀ y, L'.quadraticForm y ≠ 1)
    {κ : Type*} [Fintype κ] (S : GramLattice κ)
    (h : ((standardLattice k).orthogonalSum L').Represents ((standardLattice 1).orthogonalSum S)) :
    ∃ k', k = k' + 1 ∧ ((standardLattice k').orthogonalSum L').Represents S := by
  rw [represents_iff_vectors] at h
  obtain ⟨x, hx⟩ := h
  set v := x (Sum.inl 0)
  have hv : ((standardLattice k).orthogonalSum L').quadraticForm v = 1 := by
    have := hx (Sum.inl 0) (Sum.inl 0)
    simpa [quadraticForm, standardLattice, diagonalLattice] using this
  rw [orthogonalSum_quadraticForm, standard_quadraticForm] at hv
  have h1 := (standardLattice k).quadraticForm_nonneg (v ∘ Sum.inl)
  have h2 := L'.quadraticForm_nonneg (v ∘ Sum.inr)
  rw [standard_quadraticForm] at h1
  have hv2 : L'.quadraticForm (v ∘ Sum.inr) = 0 := by
    have := hL' (v ∘ Sum.inr)
    omega
  have hv1 : ∑ a, (v ∘ Sum.inl) a ^ 2 = 1 := by linarith
  obtain ⟨i, hi, hrest⟩ := eq_single_of_sum_sq _ hv1
  have hvr : v ∘ Sum.inr = 0 := (L'.quadraticForm_eq_zero_iff).mp hv2
  -- `k = k' + 1`
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := i.pos; omega⟩
  refine ⟨k', rfl, ?_⟩
  -- the vectors of `S` vanish in coordinate `i`
  have hzero : ∀ s, x (Sum.inr s) (Sum.inl i) = 0 := by
    intro s
    have hb := hx (Sum.inl 0) (Sum.inr s)
    simp only [orthogonalSum_gram, fromBlocks_apply₁₂] at hb
    rw [orthogonalSum_bilinearForm, standard_bilinearForm] at hb
    have h0 : L'.bilinearForm (v ∘ Sum.inr) (x (Sum.inr s) ∘ Sum.inr) = 0 := by
      rw [hvr, bilinearForm_zero_left]
    have hrest' : ∀ a, a ≠ i → x (Sum.inl 0) (Sum.inl a) = 0 := fun a ha => hrest a ha
    have hi' : x (Sum.inl 0) (Sum.inl i) = 1 ∨ x (Sum.inl 0) (Sum.inl i) = -1 := hi
    rw [h0, add_zero, Finset.sum_eq_single i (fun a _ ha => by
      simp only [Function.comp, hrest' a ha, zero_mul]) (by simp)] at hb
    simp only [Function.comp] at hb
    rw [Matrix.zero_apply] at hb
    rcases hi' with h | h <;> rw [h] at hb <;> linarith
  rw [represents_iff_vectors]
  refine ⟨fun s => Sum.elim (fun a => x (Sum.inr s) (Sum.inl (i.succAbove a)))
    (fun b => x (Sum.inr s) (Sum.inr b)), fun s t => ?_⟩
  have := hx (Sum.inr s) (Sum.inr t)
  simp only [orthogonalSum_gram, fromBlocks_apply₂₂] at this
  rw [← this, orthogonalSum_bilinearForm, orthogonalSum_bilinearForm, standard_bilinearForm,
      standard_bilinearForm, Fin.sum_univ_succAbove _ i]
  simp only [Function.comp, Sum.elim_inl, hzero, zero_mul, zero_add]
  rfl

/-- `I_{j+1} ⊥ S ≅ I₁ ⊥ (I_j ⊥ S)`. -/
theorem isometric_standard_succ' {κ : Type*} [Fintype κ] [DecidableEq κ] (j : ℕ)
    (S : GramLattice κ) :
    ((standardLattice (j + 1)).orthogonalSum S).Isometric
    ((standardLattice 1).orthogonalSum ((standardLattice j).orthogonalSum S)) := by
  have h1 : ((standardLattice (1 + j)).orthogonalSum S).Isometric
      ((standardLattice 1).orthogonalSum ((standardLattice j).orthogonalSum S)) :=
    ((isometric_standard_add 1 j).symm.orthogonalSum_left S).trans
        (isometric_orthogonalSum_assoc _ _ _)
  rw [Nat.add_comm] at h1
  exact h1

/-- **The complement of `I_j`.** -/
theorem represents_complement : ∀ (j : ℕ) {k m : ℕ} (L' : GramLattice (Fin m))
    (_ : ∀ y, L'.quadraticForm y ≠ 1)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (S : GramLattice κ)
    (_ : ((standardLattice k).orthogonalSum L').Represents ((standardLattice j).orthogonalSum S)),
    j ≤ k ∧ ((standardLattice (k - j)).orthogonalSum L').Represents S
  | 0, k, m, L', _, κ, _, _, S, h => by
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [Nat.sub_zero]
    exact h.trans (represents_orthogonalSum_right (standardLattice 0) S)
  | j + 1, k, m, L', hL', κ, _, _, S, h => by
    have h' := h.trans (isometric_standard_succ' j S).represents
    obtain ⟨k', rfl, hk'⟩ := represents_complement_one L' hL' _ h'
    obtain ⟨hj, hS⟩ := represents_complement j L' hL' S hk'
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_add_right]
    exact hS

end KimKimOh
