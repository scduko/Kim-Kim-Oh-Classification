import KimKimOh.Classification.Short
import KimKimOh.GramLattice.Reduction2

/-!
# The steps of the 2-universal candidate list (KKO §3)

Each lemma says what a lattice `Iₖ ⊥ M` must contain in `M` if it represents a given binary
lattice. The parts in `Iₖ` are short, so the finite cases are checked by the kernel over the
lists `vectorsOfNorm`.

* `split_unit`: a vector of norm 1 splits off.
* `step_A2`: `I₂ ⊥ M ⊇ A₂` with no norm 1 in `M` gives `M ⊇ A₂`.
* `step_213`: `I₃ ⊥ M ⊇ [2,1,3]` gives a vector of norm 1 or 2 in `M`.
* `step_214`: `I₄ ⊥ M ⊇ [2,1,4]` gives a vector of norm 1, 2 or 3 in `M`.
-/

namespace KimKimOh

open Matrix GramLattice

/-- A vector of norm 1 splits off. -/
theorem split_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (L : GramLattice ι) {v : ι → ℤ}
    (hv : L.quadraticForm v = 1) : ∃ (m : ℕ) (N : GramLattice (Fin m)), 1 + m = Fintype.card ι ∧
      L.Isometric ((standardLattice 1).orthogonalSum N) := by
  have hrep : L.Represents (standardLattice 1) := by
    rw [represents_iff_vectors]
    refine ⟨fun _ => v, fun i j => ?_⟩
    fin_cases i
    fin_cases j
    simpa [standardLattice, diagonalLattice, quadraticForm] using hv
  have hdet : (standardLattice 1).gram.det = 1 := by
    simp [standardLattice, diagonalLattice]
  simpa using L.exists_split (standardLattice 1) hdet hrep

/-- In a representation by `L ⊥ M`, the norms add up. -/
theorem norms_of_orthogonalSum {ι κ μ : Type*} [Fintype ι] [Fintype κ] {L : GramLattice ι}
    {M : GramLattice κ} {S : Matrix μ μ ℤ} {x : μ → ι → ℤ} {y : μ → κ → ℤ}
    (h : ∀ i j, L.bilinearForm (x i) (x j) + M.bilinearForm (y i) (y j) = S i j) (i : μ) :
    L.quadraticForm (x i) + M.quadraticForm (y i) = S i i :=
  h i i

theorem standard_mem {k : ℕ} {x : Fin k → ℤ} {n : ℕ} (h : (standardLattice k).quadraticForm x = n) :
    x ∈ vectorsOfNorm k n :=
  mem_vectorsOfNorm_of_quadraticForm h

/-! ### `I₂ ⊥ M ⊇ A₂` -/

theorem vectors_A2 : ∀ a ∈ vectorsOfNorm 2 2, ∀ b ∈ vectorsOfNorm 2 2 ++ vectorsOfNorm 2 0,
    ∑ i, a i * b i ≠ -1 := by decide +kernel

/-- If `I₂ ⊥ M` represents `A₂` and `M` has no vector of norm 1, then `M ⊇ A₂`. -/
theorem step_A2 {κ : Type*} [Fintype κ] (M : GramLattice κ)
    (h : ((standardLattice 2).orthogonalSum M).Represents rootA2) :
    (∃ y, M.quadraticForm y = 1) ∨ M.Represents rootA2 := by
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨x, y, hxy⟩ := h
  by_cases h1 : ∃ y, M.quadraticForm y = 1
  · exact Or.inl h1
  right
  push Not at h1
  have hA : ∀ i j, rootA2.gram i j = ![![2, -1], ![-1, 2]] i j := fun i j => rfl
  have hn : ∀ i, (standardLattice 2).quadraticForm (x i) + M.quadraticForm (y i) = 2 := fun i => by
    have := norms_of_orthogonalSum hxy i
    rw [this, hA]
    fin_cases i <;> rfl
  have hq : ∀ i, M.quadraticForm (y i) = 0 ∨ M.quadraticForm (y i) = 2 := fun i => by
    have h0 := (standardLattice 2).quadraticForm_nonneg (x i)
    have h2 := M.quadraticForm_nonneg (y i)
    have := h1 (y i)
    have := hn i
    omega
  -- the off-diagonal entry
  have hoff : (standardLattice 2).bilinearForm (x 0) (x 1) + M.bilinearForm (y 0) (y 1) = -1 := by
    rw [hxy, hA]
    rfl
  -- a zero part in `M` forces a vector pair in `I₂` with pairing `-1`
  have key : ∀ i j, i ≠ j → M.quadraticForm (y i) = 0 → False := by
    intro i j hij hi
    have hy : y i = 0 := (M.quadraticForm_eq_zero_iff).mp hi
    have hbf : (standardLattice 2).bilinearForm (x i) (x j) = -1 := by
      have := hxy i j
      rw [hy, bilinearForm_zero_left, add_zero, hA] at this
      fin_cases i <;> fin_cases j <;> simp_all
    have hxi : x i ∈ vectorsOfNorm 2 2 := standard_mem (by have := hn i; omega)
    have hxj : x j ∈ vectorsOfNorm 2 2 ++ vectorsOfNorm 2 0 := by
      rcases hq j with h | h
      · exact List.mem_append_left _ (standard_mem (by have := hn j; omega))
      · exact List.mem_append_right _ (standard_mem (by have := hn j; omega))
    exact vectors_A2 _ hxi _ hxj (by rw [← standard_bilinearForm]; exact hbf)
  have hq2 : ∀ i, M.quadraticForm (y i) = 2 := fun i => by
    rcases hq i with h | h
    · exact absurd (key i (if i = 0 then 1 else 0) (by fin_cases i <;> decide) h) id
    · exact h
  have hx0 : ∀ i, x i = 0 := fun i => by
    have := hn i
    rw [hq2 i] at this
    exact ((standardLattice 2).quadraticForm_eq_zero_iff).mp (by omega)
  rw [represents_iff_vectors]
  refine ⟨y, fun i j => ?_⟩
  have := hxy i j
  rw [hx0 i, hx0 j, bilinearForm_zero_left, zero_add] at this
  exact this

/-! ### `I₃ ⊥ M ⊇ [2,1,3]` -/

theorem vectors_213 : ∀ a ∈ vectorsOfNorm 3 2, ∀ b ∈ vectorsOfNorm 3 3, ∑ i, a i * b i ≠ 1 := by
  decide +kernel

/-- If `I₃ ⊥ M` represents `[2,1,3]`, then `M` has a vector of norm 1 or 2. -/
theorem step_213 {κ : Type*} [Fintype κ] (M : GramLattice κ)
    (h : ((standardLattice 3).orthogonalSum M).Represents bracket213) :
    ∃ y, M.quadraticForm y = 1 ∨ M.quadraticForm y = 2 := by
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨x, y, hxy⟩ := h
  by_contra hno
  push Not at hno
  have hG : ∀ i j, bracket213.gram i j = ![![2, 1], ![1, 3]] i j := fun i j => rfl
  have hn0 : (standardLattice 3).quadraticForm (x 0) + M.quadraticForm (y 0) = 2 := by
    rw [norms_of_orthogonalSum hxy, hG]; rfl
  have hn1 : (standardLattice 3).quadraticForm (x 1) + M.quadraticForm (y 1) = 3 := by
    rw [norms_of_orthogonalSum hxy, hG]; rfl
  have hoff : (standardLattice 3).bilinearForm (x 0) (x 1) + M.bilinearForm (y 0) (y 1) = 1 := by
    rw [hxy, hG]; rfl
  have hp0 := (standardLattice 3).quadraticForm_nonneg (x 0)
  have hp1 := (standardLattice 3).quadraticForm_nonneg (x 1)
  have hq0 := M.quadraticForm_nonneg (y 0)
  have hq1 := M.quadraticForm_nonneg (y 1)
  obtain ⟨h01, h02⟩ := hno (y 0)
  obtain ⟨h11, h12⟩ := hno (y 1)
  -- `y 0 = 0`
  have hy0 : y 0 = 0 := (M.quadraticForm_eq_zero_iff).mp (by omega)
  rw [hy0, bilinearForm_zero_left, add_zero] at hoff
  rw [hy0] at hn0
  simp only [quadraticForm, bilinearForm_zero_left, add_zero] at hn0
  by_cases hy1 : M.quadraticForm (y 1) = 0
  · have hx0 := standard_mem (n := 2) (by simp only [quadraticForm] at hn0 ⊢; omega)
    have hx1 := standard_mem (n := 3) (by omega : (standardLattice 3).quadraticForm (x 1) = (3 : ℕ))
    exact vectors_213 _ hx0 _ hx1 (by rw [← standard_bilinearForm]; exact hoff)
  · -- `M.qf (y 1) = 3`, so `x 1 = 0`
    have hx1 : x 1 = 0 := ((standardLattice 3).quadraticForm_eq_zero_iff).mp (by omega)
    rw [hx1, bilinearForm_zero_right] at hoff
    exact absurd hoff (by norm_num)

/-! ### `I₄ ⊥ M ⊇ [2,1,4]` -/

theorem vectors_214 : ∀ a ∈ vectorsOfNorm 4 2, ∀ b ∈ vectorsOfNorm 4 4, ∑ i, a i * b i ≠ 1 := by
  decide +kernel

/-- If `I₄ ⊥ M` represents `[2,1,4]`, then `M` has a vector of norm 1, 2 or 3. -/
theorem step_214 {κ : Type*} [Fintype κ] (M : GramLattice κ)
    (h : ((standardLattice 4).orthogonalSum M).Represents bracket214) :
    ∃ y, M.quadraticForm y = 1 ∨ M.quadraticForm y = 2 ∨ M.quadraticForm y = 3 := by
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨x, y, hxy⟩ := h
  by_contra hno
  push Not at hno
  have hG : ∀ i j, bracket214.gram i j = ![![2, 1], ![1, 4]] i j := fun i j => rfl
  have hn0 : (standardLattice 4).quadraticForm (x 0) + M.quadraticForm (y 0) = 2 := by
    rw [norms_of_orthogonalSum hxy, hG]; rfl
  have hn1 : (standardLattice 4).quadraticForm (x 1) + M.quadraticForm (y 1) = 4 := by
    rw [norms_of_orthogonalSum hxy, hG]; rfl
  have hoff : (standardLattice 4).bilinearForm (x 0) (x 1) + M.bilinearForm (y 0) (y 1) = 1 := by
    rw [hxy, hG]; rfl
  have hp0 := (standardLattice 4).quadraticForm_nonneg (x 0)
  have hp1 := (standardLattice 4).quadraticForm_nonneg (x 1)
  have hq0 := M.quadraticForm_nonneg (y 0)
  have hq1 := M.quadraticForm_nonneg (y 1)
  obtain ⟨h01, h02, h03⟩ := hno (y 0)
  obtain ⟨h11, h12, h13⟩ := hno (y 1)
  have hy0 : y 0 = 0 := (M.quadraticForm_eq_zero_iff).mp (by omega)
  rw [hy0, bilinearForm_zero_left, add_zero] at hoff
  rw [hy0] at hn0
  simp only [quadraticForm, bilinearForm_zero_left, add_zero] at hn0
  by_cases hy1 : M.quadraticForm (y 1) = 0
  · have hx0 := standard_mem (n := 2) (by simp only [quadraticForm] at hn0 ⊢; omega)
    have hx1 := standard_mem (n := 4) (by omega : (standardLattice 4).quadraticForm (x 1) = (4 : ℕ))
    exact vectors_214 _ hx0 _ hx1 (by rw [← standard_bilinearForm]; exact hoff)
  · have hx1 : x 1 = 0 := ((standardLattice 4).quadraticForm_eq_zero_iff).mp (by omega)
    rw [hx1, bilinearForm_zero_right] at hoff
    exact absurd hoff (by norm_num)

end KimKimOh
