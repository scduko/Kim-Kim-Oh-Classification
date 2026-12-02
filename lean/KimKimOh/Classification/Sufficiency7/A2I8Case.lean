import KimKimOh.Classification.Sufficiency7.A2I8Defs
import KimKimOh.Classification.Sufficiency7.Mod3

/-!
# One case of a sublattice of `A₂ ⊥ I₈`

`X : ℤ^{10×n}` represents `S` by `A₂ ⊥ I₈ = block 1`. Suppose the `I₈` part `Z` satisfies one linear
congruence `∑ₐ sₐ Zₐⱼ ≡ 0 (mod d)`, and `N` is a basis of the lattice `{x : s · x ≡ 0 (mod d)}`: an
integral `M` with `N M = d·1` and `M ≡ c ⊗ s (mod d)`. Then `Z = N Y` with `Y = M Z / d` integral,
so `S` is represented by `A₂ ⊥ Nᵀ N`; an embedding `F` of `A₂ ⊥ Nᵀ N` into `E₇g ⊥ I₇` gives
`(orthogonalSumFin gluedE7 (standardLattice 7)).Represents S` (`represents_of_case`). Moving the
rows of `Z` by a signed permutation does not change `Zᵀ Z` (`gram_signPerm`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

/-- **Lifting to an index-`d` sublattice**: if `N M = d·1` and `M ≡ c ⊗ s (mod d)`, a matrix `Z`
whose columns satisfy `s · Z ≡ 0 (mod d)` is `N Y` for an integral `Y` (namely `M Z / d`). -/
theorem exists_lift {m n : ℕ} {d : ℤ} (hd : d ≠ 0) {s c : Fin m → ℤ}
    {N M : Matrix (Fin m) (Fin m) ℤ}
    (hNM : N * M = d • 1) (hmod : ∀ i a, d ∣ M i a - c i * s a) (Z : Matrix (Fin m) (Fin n) ℤ)
    (hZ : ∀ j, d ∣ ∑ a, s a * Z a j) : ∃ Y : Matrix (Fin m) (Fin n) ℤ, N * Y = Z := by
  have hMZ : ∀ i j, d ∣ (M * Z) i j := by
    intro i j
    have e : (M * Z) i j = ∑ a, (M i a - c i * s a) * Z a j + c i * ∑ a, s a * Z a j := by
      simp only [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring
    rw [e]
    exact dvd_add (Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (hmod i a) _)
      (dvd_mul_of_dvd_right (hZ j) _)
  set Y : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j => (M * Z) i j / d
  have hdY : d • Y = M * Z := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Y, of_apply]
    exact Int.mul_ediv_cancel' (hMZ i j)
  refine ⟨Y, ?_⟩
  have h : d • (N * Y) = d • Z := by
    rw [← Matrix.mul_smul, hdY, ← Matrix.mul_assoc, hNM, Matrix.smul_mul, Matrix.one_mul]
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hd this

/-- **One case**: a congruence modulo `d` on the `I₈` part and an embedding of `A₂ ⊥ Nᵀ N`. -/
theorem represents_of_case {n : ℕ} (S : GramLattice (Fin n)) (X : Matrix (Fin (2 + 8)) (Fin n) ℤ)
    (hX : Xᵀ * block 1 * X = S.gram) (d : ℤ) (hd : d ≠ 0) (s c : Fin 8 → ℤ)
    (N M : Matrix (Fin 8) (Fin 8) ℤ) (F : Matrix (Fin 15) (Fin (2 + 8)) ℤ)
    (hNM : N * M = d • 1) (hmod : ∀ i a, d ∣ M i a - c i * s a)
        (hF : Fᵀ * gE7gI7 * F = block (Nᵀ * N))
    (hZ : ∀ j, d ∣ ∑ a, s a * X (Fin.natAdd 2 a) j) :
    (orthogonalSumFin gluedE7 (standardLattice 7)).Represents S := by
  obtain ⟨Y, hNY⟩ := exists_lift hd hNM hmod (Matrix.of fun a j => X (Fin.natAdd 2 a) j)
    (by simpa using hZ)
  set W : Matrix (Fin (2 + 8)) (Fin n) ℤ :=
    Matrix.of fun r j => Fin.addCases (m := 2) (n := 8) (fun a => X (Fin.castAdd 8 a) j)
        (fun a => Y a j) r
  refine ⟨F * W, ?_⟩
  calc (F * W)ᵀ * gE7gI7 * (F * W) = Wᵀ * (Fᵀ * gE7gI7 * F) * W := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = Wᵀ * block (Nᵀ * N) * W := by rw [hF]
    _ = S.gram := by
      rw [← hX]
      ext i j
      rw [block_apply, block_apply]
      have e1 : (Matrix.of fun (a : Fin 2) (l : Fin n) => W (Fin.castAdd 8 a) l) =
          Matrix.of fun (a : Fin 2) (l : Fin n) => X (Fin.castAdd 8 a) l := by
        ext a l; simp [W]
      have e2 : (Matrix.of fun (a : Fin 8) (l : Fin n) => W (Fin.natAdd 2 a) l) = Y := by
        ext a l; simp [W]
      rw [e1, e2]
      congr 1
      rw [Matrix.mul_one, ← Matrix.mul_assoc Yᵀ, ← transpose_mul, Matrix.mul_assoc, hNY]

/-- Signed permutations of the rows preserve the Gram matrix. -/
theorem gram_signPerm {n : ℕ} (Z : Matrix (Fin 8) (Fin n) ℤ) (σ : Equiv.Perm (Fin 8))
    (ε : Fin 8 → ℤ)
    (hε : ∀ a, ε a * ε a = 1) :
    (Matrix.of fun (b : Fin 8) (j : Fin n) => ε (σ.symm b) * Z (σ.symm b) j)ᵀ *
      (Matrix.of fun (b : Fin 8) (j : Fin n) => ε (σ.symm b) * Z (σ.symm b) j) = Zᵀ * Z := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, of_apply]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.symm_apply_apply]
  linear_combination (Z a i * Z a j) * hε a

end KimKimOh.Classification.Sufficiency7
