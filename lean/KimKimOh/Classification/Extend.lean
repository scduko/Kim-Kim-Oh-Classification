import KimKimOh.Classification.Schur
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Extending a basis of a maximal sublattice

Let `L` have rank `k + 1` and represent `R` of rank `k`, with `p = det R` prime and `R` maximal at
`p`: no vector `α ≢ 0 (mod p)` has `p ∣ R α` and `p² ∣ αᵀ R α` (`MaximalAt`), that is, `R` has no
integral overlattice of index `p`. Then a basis of `R` extends to a basis of `L`
(`exists_basis_ext`): there are `X` with `Xᵀ G X = R` and `y` such that every vector of `L` is
`X a + t y`.

By `exists_glue`, `L ⊇ R ⊥ N` with `N = ℤ u` of rank one and `p L ⊆ R ⊥ N`: every `v` has
`p v = X α + β u`. If `p ∣ β` for every `v`, then `y = u`. Otherwise some `v₀` has `p ∤ β₀`, and
`y = j v₀ + m u` with `j β₀ + m p = 1` has `p y = X (j α₀) + u`. In both cases `v - t y` is
`X α' / p` for some `t`, and maximality gives `p ∣ α'` (`dvd_of_smul_eq`).
-/

namespace KimKimOh

open Matrix GramLattice

/-- `R` is maximal at `p`: `p ∣ R α` and `p² ∣ αᵀ R α` imply `p ∣ α`. -/
def MaximalAt {k : ℕ} (R : Matrix (Fin k) (Fin k) ℤ) (p : ℤ) : Prop :=
  ∀ α : Fin k → ℤ, (∀ i, p ∣ (R *ᵥ α) i) → p ^ 2 ∣ α ⬝ᵥ (R *ᵥ α) → ∀ i, p ∣ α i

theorem pairV_mulVec {ι : Type*} [Fintype ι] (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ)
    (α : Fin k → ℤ) : pairV L X (X *ᵥ α) = (Xᵀ * L.gram * X) *ᵥ α := by
  simp only [pairV, mulVec_mulVec, Matrix.mul_assoc]

/-- **Maximality.** If `p v = X α`, then `p ∣ α`. -/
theorem dvd_of_smul_eq {ι : Type*} [Fintype ι] (L : GramLattice ι) {k : ℕ}
    (X : Matrix ι (Fin k) ℤ) {p : ℤ} (hmax : MaximalAt (Xᵀ * L.gram * X) p) {v : ι → ℤ}
    {α : Fin k → ℤ} (h : p • v = X *ᵥ α) : ∃ γ, α = p • γ := by
  have h1 : ∀ i, p ∣ ((Xᵀ * L.gram * X) *ᵥ α) i := fun i => by
    refine ⟨pairV L X v i, ?_⟩
    rw [← pairV_mulVec, ← h]
    simp only [pairV, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have h2 : p ^ 2 ∣ α ⬝ᵥ ((Xᵀ * L.gram * X) *ᵥ α) := by
    refine ⟨L.quadraticForm v, ?_⟩
    rw [← quadraticForm_mulVec, ← h, quadraticForm, bilinearForm_smul_left, bilinearForm_smul_right,
        ← quadraticForm]
    ring
  choose γ hγ using hmax α h1 h2
  exact ⟨γ, funext fun i => by simp [hγ i]⟩

/-- **Extending a basis of a maximal sublattice of prime determinant.** -/
theorem exists_basis_ext {k : ℕ} (L : GramLattice (Fin (k + 1))) (R : GramLattice (Fin k))
    (hp : Prime R.gram.det) (hmax : MaximalAt R.gram R.gram.det) (h : L.Represents R) :
    ∃ (X : Matrix (Fin (k + 1)) (Fin k) ℤ) (y : Fin (k + 1) → ℤ), Xᵀ * L.gram * X = R.gram ∧
      ∀ v, ∃ (a : Fin k → ℤ) (t : ℤ), v = X *ᵥ a + t • y := by
  obtain ⟨m, N, W, hW, hcard, ⟨Z, hWZ⟩, -⟩ := L.exists_glue R h
  simp only [Fintype.card_fin] at hcard
  obtain rfl : m = 1 := by omega
  set p := R.gram.det with hpdef
  have hp0 : p ≠ 0 := hp.ne_zero
  set X : Matrix (Fin (k + 1)) (Fin k) ℤ := Matrix.of fun a i => W a (Sum.inl i)
  set u : Fin (k + 1) → ℤ := fun a => W a (Sum.inr 0)
  have hX : Xᵀ * L.gram * X = R.gram := by
    ext i j
    have := congrFun (congrFun hW (Sum.inl i)) (Sum.inl j)
    rw [transpose_mul_mul_apply] at this
    rw [transpose_mul_mul_apply]
    simpa [X, orthogonalSum_gram] using this
  have hmaxX : MaximalAt (Xᵀ * L.gram * X) p := by rw [hX]; exact hmax
  -- every `v` has `p v = X α + β u`
  have hdec : ∀ z : Fin k ⊕ Fin 1 → ℤ, W *ᵥ z =
      X *ᵥ (fun i => z (Sum.inl i)) + z (Sum.inr 0) • u := by
    intro z
    funext a
    simp [X, u, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  set α : (Fin (k + 1) → ℤ) → Fin k → ℤ := fun v i => (Z *ᵥ v) (Sum.inl i)
  set β : (Fin (k + 1) → ℤ) → ℤ := fun v => (Z *ᵥ v) (Sum.inr 0)
  have hpv : ∀ v, p • v = X *ᵥ α v + β v • u := by
    intro v
    rw [← hdec, mulVec_mulVec, hWZ, smul_mulVec, one_mulVec]
  have hcancel : ∀ v v' : Fin (k + 1) → ℤ, p • v = p • v' → v = v' :=
    fun v v' h => smul_right_injective _ hp0 h
  by_cases hall : ∀ v, p ∣ β v
  · refine ⟨X, u, hX, fun v => ?_⟩
    obtain ⟨b, hb⟩ := hall v
    have h1 : p • (v - b • u) = X *ᵥ α v := by
      rw [smul_sub, hpv, hb, smul_smul]
      abel
    obtain ⟨γ, hγ⟩ := dvd_of_smul_eq L X hmaxX h1
    refine ⟨γ, b, hcancel _ _ ?_⟩
    rw [smul_add, ← mulVec_smul, ← hγ, ← h1, smul_sub]
    abel
  · push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    obtain ⟨m', j, hmj⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hv₀
    set y := j • v₀ + m' • u
    have hy : p • y = X *ᵥ (j • α v₀) + u := by
      rw [smul_add, smul_comm p j v₀, hpv, smul_add, smul_comm p m' u, mulVec_smul, smul_smul,
        smul_smul]
      rw [show j * β v₀ = 1 - m' * p by linarith, sub_smul, one_smul]
      abel
    refine ⟨X, y, hX, fun v => ?_⟩
    have h1 : p • (v - β v • y) = X *ᵥ (α v - β v • j • α v₀) := by
      rw [smul_sub, hpv, smul_comm p (β v) y, hy, smul_add, mulVec_sub]
      simp only [mulVec_smul]
      abel
    obtain ⟨γ, hγ⟩ := dvd_of_smul_eq L X hmaxX h1
    refine ⟨γ, β v, hcancel _ _ ?_⟩
    rw [smul_add, ← mulVec_smul, ← hγ, ← h1, smul_sub]
    abel

end KimKimOh
