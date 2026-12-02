import KimKimOh.Classification.Candidates2.Lemmas

/-!
# The step `⟨3, 3⟩` of KKO §3

`not_represents_33`: if every vector of norm at most 3 in `M` is `0` or `±u` with `Q(u) = 2`, then
`I₃ ⊥ M` does not represent `⟨3, 3⟩`. This applies to `M = ⟨2⟩` and to reduced binary lattices
`[2, b, c]` with `c ≥ 4` (`short_of_reduced`), and leaves `c ∈ {2, 3}`.
-/

namespace KimKimOh

open Matrix GramLattice

/-- `⟨3, 3⟩`. -/
def diagonal33 : GramLattice (Fin 2) := diagonalLatticeFin ![3, 3]

theorem vectors_33 : ∀ s ∈ [(-1 : ℤ), 0, 1], ∀ t ∈ [(-1 : ℤ), 0, 1],
    ∀ a ∈ vectorsOfNorm 3 (3 - 2 * s.natAbs), ∀ b ∈ vectorsOfNorm 3 (3 - 2 * t.natAbs),
    ∑ i, a i * b i + 2 * s * t ≠ 0 := by decide +kernel

/-- If the vectors of norm at most 3 in `M` are `0` and `±u` with `Q(u) = 2`, then `I₃ ⊥ M`
does not represent `⟨3, 3⟩`. -/
theorem not_represents_33 {κ : Type*} [Fintype κ] (M : GramLattice κ) (u : κ → ℤ)
    (hu : M.quadraticForm u = 2)
    (hshort : ∀ y, M.quadraticForm y ≤ 3 → ∃ s : ℤ, s ∈ [(-1 : ℤ), 0, 1] ∧ y = s • u) :
    ¬ ((standardLattice 3).orthogonalSum M).Represents diagonal33 := by
  intro h
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨x, y, hxy⟩ := h
  have hG : ∀ i j, diagonal33.gram i j = ![![3, 0], ![0, 3]] i j := fun i j => by
    fin_cases i <;> fin_cases j <;> rfl
  have hn : ∀ i, (standardLattice 3).quadraticForm (x i) + M.quadraticForm (y i) = 3 := fun i => by
    rw [norms_of_orthogonalSum hxy, hG]
    fin_cases i <;> rfl
  have hoff : (standardLattice 3).bilinearForm (x 0) (x 1) + M.bilinearForm (y 0) (y 1) = 0 := by
    rw [hxy, hG]; rfl
  have hsv : ∀ i, ∃ s : ℤ, s ∈ [(-1 : ℤ), 0, 1] ∧ y i = s • u := fun i =>
    hshort _ (by have := (standardLattice 3).quadraticForm_nonneg (x i); have := hn i; omega)
  obtain ⟨s, hs, hys⟩ := hsv 0
  obtain ⟨t, ht, hyt⟩ := hsv 1
  have hqs : ∀ (r : ℤ), r ∈ [(-1 : ℤ), 0, 1] → M.quadraticForm (r • u) = 2 * r.natAbs := by
    intro r hr
    rw [quadraticForm_smul, hu]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have hx0 : x 0 ∈ vectorsOfNorm 3 (3 - 2 * s.natAbs) := by
    refine standard_mem ?_
    have := hn 0
    rw [hys, hqs s hs] at this
    have : s.natAbs ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp
    omega
  have hx1 : x 1 ∈ vectorsOfNorm 3 (3 - 2 * t.natAbs) := by
    refine standard_mem ?_
    have := hn 1
    rw [hyt, hqs t ht] at this
    have : t.natAbs ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp
    omega
  refine vectors_33 s hs t ht _ hx0 _ hx1 ?_
  rw [hys, hyt, bilinearForm_smul_left, bilinearForm_smul_right, ← quadraticForm, hu,
      standard_bilinearForm] at hoff
  linarith

/-- In `⟨2⟩` the vectors of norm at most 3 are `0, ±1`. -/
theorem short_of_rank_one (M : GramLattice (Fin 1)) (h2 : M.gram 0 0 = 2) :
    ∀ y, M.quadraticForm y ≤ 3 → ∃ s : ℤ, s ∈ [(-1 : ℤ), 0, 1] ∧ y = s • (fun _ => 1) := by
  intro y hy
  have e : M.quadraticForm y = 2 * y 0 ^ 2 := by
    simp [quadraticForm, bilinearForm, dotProduct, mulVec, h2]
    ring
  rw [e] at hy
  have hb : -1 ≤ y 0 ∧ y 0 ≤ 1 := by constructor <;> nlinarith
  refine ⟨y 0, ?_, ?_⟩
  · have : y 0 = -1 ∨ y 0 = 0 ∨ y 0 = 1 := by omega
    rcases this with h | h | h <;> simp [h]
  · funext i
    fin_cases i
    simp

/-- In a reduced binary lattice `[2, b, c]` with `b ∈ {0, 1}` and `c ≥ 4`, the vectors of norm at
most 3 are `0, ±e₁`. -/
theorem short_of_reduced (N : GramLattice (Fin 2)) {b c : ℤ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : 4 ≤ c)
    (hN : N.gram = !![2, b; b, c]) :
    ∀ y, N.quadraticForm y ≤ 3 → ∃ s : ℤ, s ∈ [(-1 : ℤ), 0, 1] ∧ y = s • ![1, 0] := by
  intro y hy
  have e : N.quadraticForm y = 2 * y 0 ^ 2 + 2 * b * y 0 * y 1 + c * y 1 ^ 2 := by
    simp [quadraticForm, bilinearForm, dotProduct, mulVec, hN, Fin.sum_univ_two]
    ring
  rw [e] at hy
  have ht : y 1 = 0 := by
    by_contra h
    have h1 : 1 ≤ y 1 ^ 2 := by
      have : y 1 ^ 2 ≠ 0 := pow_ne_zero 2 h
      have := sq_nonneg (y 1)
      omega
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have h14 : 14 ≤ (4 * c - 2 * b ^ 2) * y 1 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * y 0 + b * y 1)]
  rw [ht] at hy
  have hs : -1 ≤ y 0 ∧ y 0 ≤ 1 := by constructor <;> nlinarith
  refine ⟨y 0, ?_, ?_⟩
  · have : y 0 = -1 ∨ y 0 = 0 ∨ y 0 = 1 := by omega
    rcases this with h | h | h <;> simp [h]
  · funext i
    fin_cases i <;> simp [ht]

end KimKimOh
