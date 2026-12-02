import KimKimOh.Classification.Candidates2.StepA2

/-!
# The step `⟨2, 3⟩` of KKO §3

`I₂ ⊥ A₂`, `I₂ ⊥ A₂ ⊥ ⟨q⟩` (`q ≥ 4`) and `I₂ ⊥ [2,1,2,1,γ]` (`γ ≥ 4`) do not represent
`⟨2, 3⟩`: their vectors of norm at most 3 lie in `I₂ ⊥ A₂`, whose short vectors are checked by the
kernel (`vectors_23`).
-/

namespace KimKimOh

open Matrix GramLattice

/-- `⟨2, 3⟩`. -/
def diagonal23 : GramLattice (Fin 2) := diagonalLatticeFin ![2, 3]

/-- The finite check, for both sign conventions `σ` of `A₂ = [2, σ, 2]`. -/
theorem vectors_23 : ∀ σ ∈ [(-1 : ℤ), 1], ∀ s ∈ [(-1 : ℤ), 0, 1], ∀ t ∈ [(-1 : ℤ), 0, 1],
    ∀ s' ∈ [(-1 : ℤ), 0, 1], ∀ t' ∈ [(-1 : ℤ), 0, 1],
    2 * s ^ 2 + 2 * σ * s * t + 2 * t ^ 2 ≤ 2 → 2 * s' ^ 2 + 2 * σ * s' * t' + 2 * t' ^ 2 ≤ 3 →
    ∀ a ∈ vectorsOfNorm 2 (2 - (2 * s ^ 2 + 2 * σ * s * t + 2 * t ^ 2)).toNat,
    ∀ b ∈ vectorsOfNorm 2 (3 - (2 * s' ^ 2 + 2 * σ * s' * t' + 2 * t' ^ 2)).toNat,
    ∑ i, a i * b i + (2 * s * s' + σ * (s * t' + t * s') + 2 * t * t') ≠ 0 := by
  decide +kernel

theorem mem_m101 {s : ℤ} (h1 : -1 ≤ s) (h2 : s ≤ 1) : s ∈ [(-1 : ℤ), 0, 1] := by
  have : s = -1 ∨ s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl | rfl <;> simp

/-- The core: `I₂ ⊥ M` does not represent `⟨2, 3⟩` if the vectors of `M` of norm at most 3 are
given by coordinates `(s, t) ∈ {-1, 0, 1}²` with the form of `[2, σ, 2]`. -/
theorem not_represents_23_core {κ : Type*} [Fintype κ] (M : GramLattice κ) (σ : ℤ)
    (hσ : σ = -1 ∨ σ = 1)
    (cs ct : (κ → ℤ) → ℤ)
    (hshort : ∀ y, M.quadraticForm y ≤ 3 → -1 ≤ cs y ∧ cs y ≤ 1 ∧ -1 ≤ ct y ∧ ct y ≤ 1)
    (hform : ∀ y y', M.quadraticForm y ≤ 3 → M.quadraticForm y' ≤ 3 →
      M.bilinearForm y y' = 2 * cs y * cs y' + σ * (cs y * ct y' + ct y * cs y') +
      2 * ct y * ct y') :
    ¬ ((standardLattice 2).orthogonalSum M).Represents diagonal23 := by
  intro h
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨x, y, hxy⟩ := h
  have hG : ∀ i j, diagonal23.gram i j = ![![2, 0], ![0, 3]] i j := fun i j => by
    fin_cases i <;> fin_cases j <;> rfl
  have hn0 : (standardLattice 2).quadraticForm (x 0) + M.quadraticForm (y 0) = 2 := by
    rw [norms_of_orthogonalSum hxy, hG]; rfl
  have hn1 : (standardLattice 2).quadraticForm (x 1) + M.quadraticForm (y 1) = 3 := by
    rw [norms_of_orthogonalSum hxy, hG]; rfl
  have hoff : (standardLattice 2).bilinearForm (x 0) (x 1) + M.bilinearForm (y 0) (y 1) = 0 := by
    rw [hxy, hG]; rfl
  have hp0 := (standardLattice 2).quadraticForm_nonneg (x 0)
  have hp1 := (standardLattice 2).quadraticForm_nonneg (x 1)
  have hl0 : M.quadraticForm (y 0) ≤ 3 := by omega
  have hl1 : M.quadraticForm (y 1) ≤ 3 := by omega
  obtain ⟨a1, a2, a3, a4⟩ := hshort _ hl0
  obtain ⟨b1, b2, b3, b4⟩ := hshort _ hl1
  have hq0 := hform _ _ hl0 hl0
  have hq1 := hform _ _ hl1 hl1
  have h01 := hform _ _ hl0 hl1
  rw [← quadraticForm] at hq0 hq1
  have hσ' : σ ∈ [(-1 : ℤ), 1] := by rcases hσ with rfl | rfl <;> simp
  refine vectors_23 σ hσ' _ (mem_m101 a1 a2) _ (mem_m101 a3 a4) _ (mem_m101 b1 b2) _
    (mem_m101 b3 b4)
    (by nlinarith) (by nlinarith) (x 0) ?_ (x 1) ?_ ?_
  · refine standard_mem ?_
    have : (standardLattice 2).quadraticForm (x 0) = 2 - M.quadraticForm (y 0) := by omega
    rw [this, hq0]
    have : 0 ≤ 2 - (2 * cs (y 0) * cs (y 0) + σ * (cs (y 0) * ct (y 0) + ct (y 0) * cs (y 0)) +
      2 * ct (y 0) * ct (y 0)) := by rw [← hq0]; omega
    rw [Int.toNat_of_nonneg (by nlinarith)]
    ring
  · refine standard_mem ?_
    have : (standardLattice 2).quadraticForm (x 1) = 3 - M.quadraticForm (y 1) := by omega
    rw [this, hq1]
    have : 0 ≤ 3 - (2 * cs (y 1) * cs (y 1) + σ * (cs (y 1) * ct (y 1) + ct (y 1) * cs (y 1)) +
      2 * ct (y 1) * ct (y 1)) := by rw [← hq1]; omega
    rw [Int.toNat_of_nonneg (by nlinarith)]
    ring
  · rw [← standard_bilinearForm, ← h01]
    exact hoff

/-- `I₂ ⊥ A₂` does not represent `⟨2, 3⟩`. -/
theorem not_represents_23_A2 : ¬ ((standardLattice 2).orthogonalSum rootA2).Represents
    diagonal23 := by
  have hbf : ∀ y y' : Fin 2 → ℤ, rootA2.bilinearForm y y' =
      2 * y 0 * y' 0 + (-1) * (y 0 * y' 1 + y 1 * y' 0) + 2 * y 1 * y' 1 := by
    intro y y'
    simp [bilinearForm, rootA2_gram, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine not_represents_23_core rootA2 (-1) (Or.inl rfl) (fun y => y 0) (fun y => y 1) ?_
    (fun y y' _ _ => hbf y y')
  intro y hy
  rw [quadraticForm, hbf] at hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0), sq_nonneg (y 1)]

/-- `I₂ ⊥ A₂ ⊥ ⟨q⟩` with `q ≥ 4` does not represent `⟨2, 3⟩`. -/
theorem not_represents_23_A2N (N : GramLattice (Fin 1)) (hq : 4 ≤ N.gram 0 0) :
    ¬ ((standardLattice 2).orthogonalSum (rootA2.orthogonalSum N)).Represents diagonal23 := by
  have hbf : ∀ y y' : Fin 2 ⊕ Fin 1 → ℤ, (rootA2.orthogonalSum N).bilinearForm y y' =
      2 * y (Sum.inl 0) * y' (Sum.inl 0) + (-1) * (y (Sum.inl 0) * y' (Sum.inl 1) +
        y (Sum.inl 1) * y' (Sum.inl 0)) + 2 * y (Sum.inl 1) * y' (Sum.inl 1) +
        N.gram 0 0 * y (Sum.inr 0) * y' (Sum.inr 0) := by
    intro y y'
    rw [orthogonalSum_bilinearForm]
    simp [bilinearForm, rootA2_gram, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine not_represents_23_core (rootA2.orthogonalSum N) (-1) (Or.inl rfl) (fun y => y (Sum.inl 0))
    (fun y => y (Sum.inl 1)) ?_ ?_
  · intro y hy
    rw [quadraticForm, hbf] at hy
    have hz : y (Sum.inr 0) = 0 := by
      by_contra h
      have : 1 ≤ y (Sum.inr 0) ^ 2 := by
        have := pow_ne_zero 2 h
        have := sq_nonneg (y (Sum.inr 0))
        omega
      nlinarith [sq_nonneg (y (Sum.inl 0) - y (Sum.inl 1)), sq_nonneg (y (Sum.inl 0)),
        sq_nonneg (y (Sum.inl 1))]
    rw [hz] at hy
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (y (Sum.inl 0) - y (Sum.inl 1)), sq_nonneg (y (Sum.inl 0)),
        sq_nonneg (y (Sum.inl 1))]
  · intro y y' hy hy'
    have hz : ∀ v : Fin 2 ⊕ Fin 1 → ℤ, (rootA2.orthogonalSum N).quadraticForm v ≤ 3 →
        v (Sum.inr 0) = 0 := by
      intro v hv
      rw [quadraticForm, hbf] at hv
      by_contra h
      have : 1 ≤ v (Sum.inr 0) ^ 2 := by
        have := pow_ne_zero 2 h
        have := sq_nonneg (v (Sum.inr 0))
        omega
      nlinarith [sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1)), sq_nonneg (v (Sum.inl 0)),
        sq_nonneg (v (Sum.inl 1))]
    rw [hbf, hz y hy, hz y' hy']
    ring

/-- `I₂ ⊥ [2,1,2,1,γ]` with `γ ≥ 4` does not represent `⟨2, 3⟩`. -/
theorem not_represents_23_P (P : GramLattice (Fin 3)) {γ : ℤ} (hγ : 4 ≤ γ)
    (hP : P.gram = !![2, 1, 0; 1, 2, 1; 0, 1, γ]) :
    ¬ ((standardLattice 2).orthogonalSum P).Represents diagonal23 := by
  have hbf : ∀ y y' : Fin 3 → ℤ, P.bilinearForm y y' =
      2 * y 0 * y' 0 + 1 * (y 0 * y' 1 + y 1 * y' 0) + 2 * y 1 * y' 1 +
        (y 1 * y' 2 + y 2 * y' 1) + γ * y 2 * y' 2 := by
    intro y y'
    simp [bilinearForm, hP, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hz : ∀ v : Fin 3 → ℤ, P.quadraticForm v ≤ 3 → v 2 = 0 := by
    intro v hv
    rw [quadraticForm, hbf] at hv
    by_contra h
    have hu : 1 ≤ v 2 ^ 2 := by
      have := pow_ne_zero 2 h
      have := sq_nonneg (v 2)
      omega
    have h2 : v 0 ^ 2 + (v 0 + v 1) ^ 2 + (v 1 + v 2) ^ 2 ≤ 0 := by nlinarith
    have e0 : v 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2)]
    have e1 : (v 0 + v 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2)]
    have e2 : (v 1 + v 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e0
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e2
    exact h (by omega)
  refine not_represents_23_core P 1 (Or.inr rfl) (fun y => y 0) (fun y => y 1) ?_ ?_
  · intro y hy
    have h2 := hz y hy
    rw [quadraticForm, hbf, h2] at hy
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0), sq_nonneg (y 1)]
  · intro y y' hy hy'
    rw [hbf, hz y hy, hz y' hy']
    ring

end KimKimOh
