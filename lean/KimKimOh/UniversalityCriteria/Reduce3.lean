import KimKimOh.UniversalityCriteria.Basic

/-!
# Reduction of a ternary lattice (Appendix A.1)

`exists_reduced3`: every ternary lattice has a basis with Gram matrix `Γ(a, b, c; u, v, w)` where
`a` is the minimum of the lattice, `a ≤ b ≤ c`,

  `0 ≤ 2u ≤ a`, `0 ≤ 2v ≤ a`, `2|w| ≤ b`, and `w ≥ 0` if `uv = 0`.

As in the paper: a shortest vector is primitive, so it extends to a basis
(`exists_unimodular_column`); among these bases take one minimizing the sum of the last two norms;
adding or subtracting one basis vector from another gives the three inequalities; then order the
last two vectors and choose their signs.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

/-! ### Elementary changes of basis -/

/-- `e₂ ↦ e₂ + s e₁`. -/
def E12 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, s, 0; 0, 1, 0; 0, 0, 1]

/-- `e₃ ↦ e₃ + s e₁`. -/
def E13 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, s; 0, 1, 0; 0, 0, 1]

/-- `e₃ ↦ e₃ + s e₂`. -/
def E23 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, s; 0, 0, 1]

/-- `e₂ ↦ e₂ + s e₃`. -/
def E32 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, s, 1]

/-- `e₂ ↦ σ e₂`, `e₃ ↦ τ e₃`. -/
def Esgn (σ τ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, σ, 0; 0, 0, τ]

theorem conj_E12 (a b c u v w s : ℤ) :
    (E12 s)ᵀ * !![a, u, v; u, b, w; v, w, c] * E12 s =
      !![a, u + s * a, v; u + s * a, b + 2 * s * u + s * s * a, w + s * v; v, w + s * v, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem conj_E13 (a b c u v w s : ℤ) :
    (E13 s)ᵀ * !![a, u, v; u, b, w; v, w, c] * E13 s =
      !![a, u, v + s * a; u, b, w + s * u; v + s * a, w + s * u, c + 2 * s * v + s * s * a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E13, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem conj_E23 (a b c u v w s : ℤ) :
    (E23 s)ᵀ * !![a, u, v; u, b, w; v, w, c] * E23 s =
      !![a, u, v + s * u; u, b, w + s * b; v + s * u, w + s * b, c + 2 * s * w + s * s * b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E23, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem conj_E32 (a b c u v w s : ℤ) :
    (E32 s)ᵀ * !![a, u, v; u, b, w; v, w, c] * E32 s =
      !![a, u + s * v, v; u + s * v, b + 2 * s * w + s * s * c, w + s * c; v, w + s * c, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E32, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem conj_Esgn (a b c u v w σ τ : ℤ) :
    (Esgn σ τ)ᵀ * !![a, u, v; u, b, w; v, w, c] * Esgn σ τ =
      !![a, σ * u, τ * v; σ * u, σ * σ * b, σ * τ * w; τ * v, σ * τ * w, τ * τ * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Esgn, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem conj_swap23 (a b c u v w : ℤ) :
    swap23ᵀ * !![a, u, v; u, b, w; v, w, c] * swap23 = !![a, v, u; v, c, w; u, w, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap23, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Signs -/

theorem exists_sign (x : ℤ) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

/-- Signs for the last two basis vectors: `u, v ≥ 0`, and `w ≥ 0` if `uv = 0`. -/
theorem exists_signs (u v w : ℤ) : ∃ σ τ : ℤ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    0 ≤ σ * u ∧ 0 ≤ τ * v ∧ (σ * u = 0 ∨ τ * v = 0 → 0 ≤ σ * τ * w) := by
  by_cases hu : u = 0
  · subst hu
    obtain ⟨τ, hτ, hτv⟩ := exists_sign v
    obtain ⟨σ, hσ, hσw⟩ := exists_sign (τ * w)
    exact ⟨σ, τ, hσ, hτ, by simp, hτv, fun _ => by rw [mul_assoc]; exact hσw⟩
  · by_cases hv : v = 0
    · subst hv
      obtain ⟨σ, hσ, hσu⟩ := exists_sign u
      obtain ⟨τ, hτ, hτw⟩ := exists_sign (σ * w)
      exact ⟨σ, τ, hσ, hτ, hσu, by simp, fun _ => by
        rw [mul_comm σ τ, mul_assoc]; exact hτw⟩
    · obtain ⟨σ, hσ, hσu⟩ := exists_sign u
      obtain ⟨τ, hτ, hτv⟩ := exists_sign v
      refine ⟨σ, τ, hσ, hτ, hσu, hτv, fun h => ?_⟩
      exfalso
      rcases h with h | h
      · rcases hσ with rfl | rfl <;> omega
      · rcases hτ with rfl | rfl <;> omega

/-! ### The reduced basis -/

/-- **Reduced bases** (Appendix A.1). Every ternary lattice is isometric to `Γ(a, b, c; u, v, w)`
with `a` its minimum, `a ≤ b ≤ c`, `0 ≤ 2u ≤ a`, `0 ≤ 2v ≤ a`, `2|w| ≤ b`, and `w ≥ 0` if
`uv = 0`. -/
theorem exists_reduced3 (T : GramLattice (Fin 3)) :
    ∃ (a b c u v w : ℤ) (T' : GramLattice (Fin 3)), T.Isometric T' ∧
      T'.gram = !![a, u, v; u, b, w; v, w, c] ∧ MinimumGe a T' ∧ 0 < a ∧ a ≤ b ∧ b ≤ c ∧
      0 ≤ u ∧ 2 * u ≤ a ∧ 0 ≤ v ∧ 2 * v ≤ a ∧ -b ≤ 2 * w ∧ 2 * w ≤ b ∧
      (u = 0 ∨ v = 0 → 0 ≤ w) := by
  classical
  -- the minimum `n₀`, attained by `y₀`
  have hne : ∃ n : ℕ, ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ T.quadraticForm y = n := by
    refine ⟨(T.quadraticForm (Pi.single 0 1)).toNat, Pi.single 0 1, by simp, ?_⟩
    have := T.quadraticForm_nonneg (Pi.single 0 1)
    omega
  obtain ⟨y₀, hy₀, hq₀⟩ := Nat.find_spec hne
  have hmin : MinimumGe (Nat.find hne : ℤ) T := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have h0 := T.quadraticForm_nonneg y
    have := Nat.find_min' hne ⟨y, hy, (Int.toNat_of_nonneg h0).symm⟩
    omega
  generalize Nat.find hne = n₀ at hq₀ hmin
  -- a basis starting with a shortest vector
  obtain ⟨W₀, hW₀, g, hg, hyW⟩ := exists_unimodular_column y₀ hy₀
  have hcol : T.quadraticForm (fun i => W₀ i 0) = n₀ := by
    have hy : y₀ = g • (fun i => W₀ i 0) := by
      funext i
      simp [hyW i]
    have hw0 : (fun i => W₀ i 0) ≠ 0 := by
      intro h
      apply hy₀
      rw [hy, h, smul_zero]
    have h1 := hmin _ hw0
    have h2 : T.quadraticForm y₀ = g ^ 2 * T.quadraticForm (fun i => W₀ i 0) := by
      rw [hy, quadraticForm_smul]
    have hg2 : 1 ≤ g ^ 2 := by
      have := pow_ne_zero 2 hg
      have := sq_nonneg g
      omega
    have h3 : T.quadraticForm (fun i => W₀ i 0) ≤ g ^ 2 * T.quadraticForm (fun i => W₀ i 0) := by
      nlinarith [T.quadraticForm_nonneg (fun i => W₀ i 0)]
    linarith
  -- among these bases, minimize the sum of the last two norms
  have hdiag : ∀ (V : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3), 0 ≤ (Vᵀ * T.gram * V) i i := by
    intro V i
    rw [transpose_mul_mul_apply]
    exact T.quadraticForm_nonneg _
  have hB : ∃ k : ℕ, ∃ W : Matrix (Fin 3) (Fin 3) ℤ, IsUnit W.det ∧
      T.quadraticForm (fun i => W i 0) = n₀ ∧
      (Wᵀ * T.gram * W) 1 1 + (Wᵀ * T.gram * W) 2 2 = k := by
    refine ⟨((W₀ᵀ * T.gram * W₀) 1 1 + (W₀ᵀ * T.gram * W₀) 2 2).toNat, W₀, hW₀, hcol, ?_⟩
    have h1 := hdiag W₀ 1
    have h2 := hdiag W₀ 2
    omega
  obtain ⟨W, hW, hWcol, hWk⟩ := Nat.find_spec hB
  have hWmin : ∀ W' : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit W'.det → T.quadraticForm (fun i => W' i 0) = n₀ →
      (Wᵀ * T.gram * W) 1 1 + (Wᵀ * T.gram * W) 2 2 ≤
        (W'ᵀ * T.gram * W') 1 1 + (W'ᵀ * T.gram * W') 2 2 := by
    intro W' hW' hcol'
    have h1 := hdiag W' 1
    have h2 := hdiag W' 2
    have := Nat.find_min' hB ⟨W', hW', hcol', (Int.toNat_of_nonneg (add_nonneg h1 h2)).symm⟩
    rw [hWk]
    omega
  -- the lattice in this basis
  obtain ⟨a, b, c, u, v, w, hS⟩ : ∃ a b c u v w : ℤ,
      (T.conj W hW).gram = !![a, u, v; u, b, w; v, w, c] :=
    ⟨_, _, _, _, _, _, gram_eq_rank3 (T.conj W hW)⟩
  have hiso₁ : T.Isometric (T.conj W hW) := isometric_conj T W hW
  have hmin₁ : MinimumGe (n₀ : ℤ) (T.conj W hW) := hmin.of_isometric hiso₁
  have han : a = n₀ := by
    have h1 : (T.conj W hW).gram 0 0 = a := by rw [hS]; rfl
    rw [← h1, conj_gram, transpose_mul_mul_apply]
    exact hWcol
  have hmove : ∀ V : Matrix (Fin 3) (Fin 3) ℤ, IsUnit V.det →
      (∀ i, V i 0 = if i = 0 then 1 else 0) →
      b + c ≤ (Vᵀ * !![a, u, v; u, b, w; v, w, c] * V) 1 1 +
        (Vᵀ * !![a, u, v; u, b, w; v, w, c] * V) 2 2 := by
    intro V hV hV0
    have hcol' : T.quadraticForm (fun i => (W * V) i 0) = n₀ := by
      have e : (fun i => (W * V) i 0) = fun i => W i 0 := by
        funext i
        simp [Matrix.mul_apply, hV0]
      rw [e]
      exact hWcol
    have h := hWmin (W * V) (isUnit_det_mul hW hV) hcol'
    have e : (W * V)ᵀ * T.gram * (W * V) = Vᵀ * (T.conj W hW).gram * V := by
      rw [conj_gram, transpose_mul]
      simp only [Matrix.mul_assoc]
    have e' : Wᵀ * T.gram * W = (T.conj W hW).gram := rfl
    rw [e, e', hS] at h
    exact h
  -- the inequalities
  have hu1 := hmove (E12 1) (by simp [E12, det_fin_three]) (by intro i; fin_cases i <;> simp [E12])
  have hu2 := hmove (E12 (-1)) (by simp [E12, det_fin_three])
    (by intro i; fin_cases i <;> simp [E12])
  have hv1 := hmove (E13 1) (by simp [E13, det_fin_three]) (by intro i; fin_cases i <;> simp [E13])
  have hv2 := hmove (E13 (-1)) (by simp [E13, det_fin_three])
    (by intro i; fin_cases i <;> simp [E13])
  have hw1 := hmove (E23 1) (by simp [E23, det_fin_three]) (by intro i; fin_cases i <;> simp [E23])
  have hw2 := hmove (E23 (-1)) (by simp [E23, det_fin_three])
    (by intro i; fin_cases i <;> simp [E23])
  have hw3 := hmove (E32 1) (by simp [E32, det_fin_three]) (by intro i; fin_cases i <;> simp [E32])
  have hw4 := hmove (E32 (-1)) (by simp [E32, det_fin_three])
    (by intro i; fin_cases i <;> simp [E32])
  rw [conj_E12] at hu1 hu2
  rw [conj_E13] at hv1 hv2
  rw [conj_E23] at hw1 hw2
  rw [conj_E32] at hw3 hw4
  simp at hu1 hu2 hv1 hv2 hw1 hw2 hw3 hw4
  -- `a` is the minimum
  have hqb : (T.conj W hW).quadraticForm ![0, 1, 0] = b := by
    simp [quadraticForm, bilinearForm, hS, dotProduct, mulVec, Fin.sum_univ_three, -conj_gram]
  have hqc : (T.conj W hW).quadraticForm ![0, 0, 1] = c := by
    simp [quadraticForm, bilinearForm, hS, dotProduct, mulVec, Fin.sum_univ_three, -conj_gram]
  have hqa : (T.conj W hW).quadraticForm ![1, 0, 0] = a := by
    simp [quadraticForm, bilinearForm, hS, dotProduct, mulVec, Fin.sum_univ_three, -conj_gram]
  have hapos : 0 < a := by
    rw [← hqa]
    exact (T.conj W hW).quadraticForm_pos fun h => by simpa using congrFun h 0
  have hab : a ≤ b := by
    rw [← hqb, han]
    exact hmin₁ _ fun h => by simpa using congrFun h 1
  have hac : a ≤ c := by
    rw [← hqc, han]
    exact hmin₁ _ fun h => by simpa using congrFun h 2
  -- order the last two vectors
  obtain ⟨b', c', u', v', w', T₂, hiso₂, hS₂, hab', hbc', hu', hu'', hv', hv'', hw', hw''⟩ :
      ∃ (b' c' u' v' w' : ℤ) (T₂ : GramLattice (Fin 3)), T.Isometric T₂ ∧
        T₂.gram = !![a, u', v'; u', b', w'; v', w', c'] ∧ a ≤ b' ∧ b' ≤ c' ∧
        -a ≤ 2 * u' ∧ 2 * u' ≤ a ∧ -a ≤ 2 * v' ∧ 2 * v' ≤ a ∧ -b' ≤ 2 * w' ∧ 2 * w' ≤ b' := by
    rcases le_total b c with hbc | hbc
    · exact ⟨b, c, u, v, w, _, hiso₁, hS, hab, hbc, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
    · refine ⟨c, b, v, u, w, (T.conj W hW).conj swap23 isUnit_det_swap23,
        hiso₁.trans (isometric_conj _ _ _), ?_, hac, hbc, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
      rw [conj_gram, hS, conj_swap23]
  -- choose the signs
  obtain ⟨σ, τ, hσ, hτ, hσu, hτv, hστ⟩ := exists_signs u' v' w'
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hdet : IsUnit (Esgn σ τ).det := by
    have : (Esgn σ τ).det = σ * τ := by simp [Esgn, det_fin_three]
    rw [this]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp
  refine ⟨a, b', c', σ * u', τ * v', σ * τ * w', T₂.conj (Esgn σ τ) hdet,
    hiso₂.trans (isometric_conj _ _ _), ?_, ?_, hapos, hab', hbc', hσu, ?_, hτv, ?_, ?_, ?_, hστ⟩
  · rw [conj_gram, hS₂, conj_Esgn, hσσ, hττ, one_mul, one_mul]
  · rw [han]
    exact hmin.of_isometric (hiso₂.trans (isometric_conj _ _ _))
  · rcases hσ with rfl | rfl <;> linarith
  · rcases hτ with rfl | rfl <;> linarith
  · rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> linarith
  · rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> linarith

end UniversalityCriteria

end KimKimOh
