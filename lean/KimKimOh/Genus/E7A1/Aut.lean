import KimKimOh.Genus.E8A2.Aut
import KimKimOh.Classification.Sufficiency7.Index2
import KimKimOh.Genus.ClassNumberOneN.I6A1

/-!
# `|Aut(E₇ ⊥ A₁)| ≤ |Aut(E₈)| / 120` and `|Aut(E₇)| ≤ |Aut(E₈)| / 240`

`E₇ ⊥ A₁` is the sublattice `P71 ℤ⁸ = {x ∈ E₈ : B(r₀, x) even}` of `E₈` (coordinates of
QuadFormsKB's `e8Data`), spanned by the simple roots `0, …, 6` and the root `r₀` orthogonal to them;
its Gram matrix is `K71 = P71ᵀ G P71 = E₇ ⊥ [2]` and `det P71 = 2`.

* **Extension** (`ext`): every automorphism `σ` of `K71` extends to `E₈`, as `P71 σ P71⁻¹`. The
  radical of `K71` modulo 2 has three nonzero classes, distinguished by their norms modulo 8
  (`radical_classes`): `e₇` (the `A₁` vector, norm `2`), `κ` (`6`) and `c = κ + e₇` (`0`). So `σ`
  fixes `c` and `e₇` modulo 2 (`fix_mod_two`). The rows of `adj P71` are multiples of `ρ = r₀ᵀ G`
  modulo 2 and `P71 c` is even, so `P71 σ adj(P71)` is even (`ext_dvd`).
* **Stabilizer**: `ext σ` fixes the class `r₀` of `E₈ / 2E₈` (`ext_fix`): `ext σ r₀ = P71 σ e₇`.
* **Orbit**: the class `r₀` has 120 images under the Weyl group (`orbit71`, a tree of simple
  reflections), so its stabilizer has at most `|Aut(E₈)| / 120` elements.

As `ext` is injective, `|Aut(E₇ ⊥ A₁)| ≤ 5806080` (`card_aut_K71_le`), and as `Aut(E₇) × Aut(A₁)`
embeds in `Aut(E₇ ⊥ A₁)`, `|Aut(E₇)| ≤ 2903040` (`card_aut_G7_le`). Both are the true orders.
-/

open Matrix QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane.Mass
open QuadFormsKB.Tamagawa.Frames (blockMat)

namespace KimKimOh.E7A1

open KimOh9

theorem mem_aut_iff_gram {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Aᵀ = A) (g : GL (Fin n) ℤ) :
    g ∈ Aut (ofMatrixZ A) ↔ g.valᵀ * A * g.val = A := by
  change (∀ x, _ = _) ↔ _
  rw [eval_mulVec_eq_iff_hessian, hessian_ofMatrixZ, hA, ← two_smul ℤ A, Matrix.mul_smul,
    Matrix.smul_mul]
  exact (smul_right_injective _ two_ne_zero).eq_iff

/-! ### The sublattice -/

/-- The simple roots `0, …, 6` and `r₀ = (2, 3, 4, 6, 5, 4, 3, 2)`. -/
def P71 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 2; 0, 1, 0, 0, 0, 0, 0, 3; 0, 0, 1, 0, 0, 0, 0, 4; 0, 0, 0, 1, 0, 0, 0, 6;
    0, 0, 0, 0, 1, 0, 0, 5; 0, 0, 0, 0, 0, 1, 0, 4; 0, 0, 0, 0, 0, 0, 1, 3; 0, 0, 0, 0, 0, 0, 0, 2]

/-- The adjugate of `P71`. -/
def adjugateP71 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, -2; 0, 2, 0, 0, 0, 0, 0, -3; 0, 0, 2, 0, 0, 0, 0, -4;
    0, 0, 0, 2, 0, 0, 0, -6;
    0, 0, 0, 0, 2, 0, 0, -5; 0, 0, 0, 0, 0, 2, 0, -4; 0, 0, 0, 0, 0, 0, 2, -3; 0, 0, 0,
    0, 0, 0, 0, 1]

theorem P71_adjugate : P71 * adjugateP71 = (2 : ℤ) • 1 := by decide

theorem adjugate_P71 : adjugateP71 * P71 = (2 : ℤ) • 1 := by decide

/-- `E₇ ⊥ A₁`. -/
def K71 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, 0; 0, 0, 0,
    0, 0, 0, 0, 2]

theorem K71_eq : P71ᵀ * G * P71 = K71 := by decide

theorem K71_transpose : K71ᵀ = K71 := by decide

/-- The root `r₀`. -/
def r0 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- The class `c = κ + e₇` spanning the kernel of `P71` modulo 2. -/
def c71 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 0, 1, 1]

/-- The `A₁` vector. -/
def e7v : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]

theorem P71_e7 : P71 *ᵥ e7v = r0 := by decide

theorem P71_c_even : ∀ i, 2 ∣ (P71 *ᵥ c71) i := by decide

/-- The rows of `adj P71` are multiples of `ρ = r₀ᵀ G` modulo 2. -/
theorem adjugate_rows : ∀ i j, 2 ∣ adjugateP71 i j - c71 i * (r0 ᵥ* G) j := by decide

/-! ### The radical of `K71` modulo 2 -/

/-- The `0`/`1` lift of a vector modulo 2. -/
def lift2 (u : Fin 8 → ZMod 2) : Fin 8 → ℤ := fun i => ((u i).val : ℤ)

set_option maxRecDepth 100000 in
/-- The three nonzero classes of the radical of `K71` modulo 2: norm `2` only for `e₇`, norm `0`
(modulo 8) only for `c`. -/
theorem radical_classes : ∀ u : Fin 8 → ZMod 2, (∀ i, ((K71 *ᵥ lift2 u) i : ZMod 2) = 0) → u ≠ 0 →
    ((lift2 u ⬝ᵥ (K71 *ᵥ lift2 u)) % 8 = 2 → u = fun i => (e7v i : ZMod 2)) ∧
    ((lift2 u ⬝ᵥ (K71 *ᵥ lift2 u)) % 8 = 0 → u = fun i => (c71 i : ZMod 2)) := by
  decide +kernel

theorem K71_even (z : Fin 8 → ℤ) : 2 ∣ z ⬝ᵥ (K71 *ᵥ z) := by
  have : z ⬝ᵥ (K71 *ᵥ z) = (P71 *ᵥ z) ⬝ᵥ (G *ᵥ (P71 *ᵥ z)) := by
    rw [← K71_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec,
      vecMul_transpose, ← dotProduct_mulVec]
  rw [this, norm_eq]; exact dvd_mul_right _ _

/-- The norm modulo 8 of a vector `v` with `K71 v` even depends only on `v` modulo 2. -/
theorem norm_mod8 (v : Fin 8 → ℤ) (hv : ∀ i, 2 ∣ (K71 *ᵥ v) i) :
    v ⬝ᵥ (K71 *ᵥ v) % 8 = lift2 (fun i => (v i : ZMod 2)) ⬝ᵥ
    (K71 *ᵥ lift2 (fun i => (v i : ZMod 2))) % 8 := by
  set l := lift2 (fun i => (v i : ZMod 2))
  obtain ⟨z, hz⟩ : ∃ z : Fin 8 → ℤ, v = l + (2 : ℤ) • z := by
    refine ⟨fun i => (v i - l i) / 2, funext fun i => ?_⟩
    have : 2 ∣ v i - l i := by
      simp only [l, lift2]
      have := ZMod.val_intCast (n := 2) (v i)
      push_cast at this
      omega
    simp [Int.mul_ediv_cancel' this]
  have hl : ∀ i, 2 ∣ (K71 *ᵥ l) i := by
    intro i
    have := hv i
    rw [hz, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (Int.dvd_add_left (dvd_mul_right 2 _)).mp this
  have e : v ⬝ᵥ (K71 *ᵥ v) = l ⬝ᵥ (K71 *ᵥ l) + 4 * (z ⬝ᵥ (K71 *ᵥ l)) + 4 * (z ⬝ᵥ (K71 *ᵥ z)) := by
    have hs : l ⬝ᵥ (K71 *ᵥ z) = z ⬝ᵥ (K71 *ᵥ l) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, K71_transpose, dotProduct_comm]
    rw [hz]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hs]
    ring
  have h1 : 8 ∣ 4 * (z ⬝ᵥ (K71 *ᵥ l)) := by
    obtain ⟨t, ht⟩ : 2 ∣ z ⬝ᵥ (K71 *ᵥ l) := Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hl i) _
    exact ⟨t, by rw [ht]; ring⟩
  have h2 : 8 ∣ 4 * (z ⬝ᵥ (K71 *ᵥ z)) := by
    obtain ⟨t, ht⟩ := K71_even z
    exact ⟨t, by rw [ht]; ring⟩
  rw [e]
  omega

/-! ### Automorphisms of `K71` -/

section Aut71

variable {σ : GL (Fin 8) ℤ} (hσ : σ ∈ Aut (ofMatrixZ K71))
include hσ

/-- `K71 σ = σ⁻ᵀ K71`. -/
theorem K71_mul : K71 * σ.val = (σ⁻¹).valᵀ * K71 := by
  have h := (mem_aut_iff_gram K71_transpose σ).mp hσ
  calc K71 * σ.val = (σ.val * (σ⁻¹).val)ᵀ * K71 * σ.val := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one, Matrix.one_mul]
    _ = (σ⁻¹).valᵀ * (σ.valᵀ * K71 * σ.val) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (σ⁻¹).valᵀ * K71 := by rw [h]

/-- `σ` preserves the radical of `K71` modulo 2. -/
theorem radical_mem (v : Fin 8 → ℤ) (hv : ∀ i, 2 ∣ (K71 *ᵥ v) i) (i : Fin 8) :
    2 ∣ (K71 *ᵥ (σ.val *ᵥ v)) i := by
  rw [mulVec_mulVec, K71_mul hσ, ← mulVec_mulVec]
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hv j) _

theorem norm_pres (v : Fin 8 → ℤ) : (σ.val *ᵥ v) ⬝ᵥ (K71 *ᵥ (σ.val *ᵥ v)) = v ⬝ᵥ (K71 *ᵥ v) := by
  have := hσ v
  rwa [eval_ofMatrixZ, eval_ofMatrixZ] at this

omit hσ in
/-- `σ v` is nonzero modulo 2 if `v` is. -/
theorem ne_zero_mod2 (v : Fin 8 → ℤ) (hv : ¬ ∀ i, 2 ∣ v i) : ¬ ∀ i, 2 ∣ (σ.val *ᵥ v) i := by
  intro h
  apply hv
  have e : v = (σ⁻¹).val *ᵥ (σ.val *ᵥ v) := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  intro i
  rw [e]
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

omit hσ in
theorem cast_lift2 (u : Fin 8 → ℤ) (i : Fin 8) : 2 ∣ u i - lift2 (fun i => (u i : ZMod 2)) i := by
  simp only [lift2]
  have := ZMod.val_intCast (n := 2) (u i)
  push_cast at this
  omega

/-- **`σ` fixes `e₇` and `c` modulo 2.** -/
theorem fix_mod_two (v : Fin 8 → ℤ) (hv : v = e7v ∨ v = c71) (i : Fin 8) :
    2 ∣ (σ.val *ᵥ v) i - v i := by
  set u := σ.val *ᵥ v
  have hrad : ∀ i, 2 ∣ (K71 *ᵥ u) i :=
    radical_mem hσ v (by rcases hv with rfl | rfl <;> decide)
  have hne : ¬ ∀ i, 2 ∣ u i := ne_zero_mod2 v (by rcases hv with rfl | rfl <;> decide)
  set ub : Fin 8 → ZMod 2 := fun i => (u i : ZMod 2)
  have hl : ∀ i, 2 ∣ u i - lift2 ub i := cast_lift2 u
  have hK : ∀ i, ((K71 *ᵥ lift2 ub) i : ZMod 2) = 0 := by
    intro i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : (K71 *ᵥ lift2 ub) i = (K71 *ᵥ u) i - (K71 *ᵥ (u - lift2 ub)) i := by
      rw [mulVec_sub]; simp
    rw [this]
    refine dvd_sub (hrad i) ?_
    simp only [mulVec, dotProduct, Pi.sub_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hl j) _
  have hub : ub ≠ 0 := by
    intro h0
    apply hne
    intro i
    have := congrFun h0 i
    simpa [ub, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  have hN := norm_mod8 u hrad
  rw [norm_pres hσ] at hN
  obtain ⟨h2, h0⟩ := radical_classes ub hK hub
  have key : ub = fun i => (v i : ZMod 2) := by
    rcases hv with rfl | rfl
    · exact h2 (by rw [← hN]; decide)
    · exact h0 (by rw [← hN]; decide)
  have := congrFun key i
  simp only [ub] at this
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp this.symm

/-- **`P71 σ adj(P71)` is even.** -/
theorem ext_dvd (i j : Fin 8) : 2 ∣ (P71 * σ.val * adjugateP71) i j := by
  rw [Matrix.mul_apply]
  have e : ∑ l, (P71 * σ.val) i l * adjugateP71 l j = (r0 ᵥ* G) j * (P71 *ᵥ (σ.val *ᵥ c71)) i +
      ∑ l, (P71 * σ.val) i l * (adjugateP71 l j - c71 l * (r0 ᵥ* G) j) := by
    rw [mulVec_mulVec]
    simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  refine dvd_add (dvd_mul_of_dvd_right ?_ _)
      (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (adjugate_rows l j) _)
  have : P71 *ᵥ (σ.val *ᵥ c71) = P71 *ᵥ c71 + P71 *ᵥ (σ.val *ᵥ c71 - c71) := by
    rw [← mulVec_add]; simp
  rw [this, Pi.add_apply]
  refine dvd_add (P71_c_even i) ?_
  simp only [mulVec, dotProduct, Pi.sub_apply]
  exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (fix_mod_two hσ c71 (Or.inr rfl) l) _

/-- `P71 σ P71⁻¹`, integral by `ext_dvd`. -/
def extM (σ : GL (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (P71 * σ.val * adjugateP71) i j / 2

theorem two_extM : (2 : ℤ) • extM σ = P71 * σ.val * adjugateP71 := by
  ext i j; simp [extM, Int.mul_ediv_cancel' (ext_dvd hσ i j)]

theorem extM_P71 : extM σ * P71 = P71 * σ.val := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℤ) ≠ 0)
  show (2 : ℤ) • (extM σ * P71) = (2 : ℤ) • (P71 * σ.val)
  rw [← Matrix.smul_mul, two_extM hσ, Matrix.mul_assoc, adjugate_P71, Matrix.mul_smul,
      Matrix.mul_one]

end Aut71

/-- Matrices that agree after multiplication by `P71` on the right agree. -/
theorem cancel_P71 {X Y : Matrix (Fin 8) (Fin 8) ℤ} (h : X * P71 = Y * P71) : X = Y := by
  have := congrArg (· * adjugateP71) h
  simp only [Matrix.mul_assoc, P71_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact smul_right_injective _ (two_ne_zero : (2 : ℤ) ≠ 0) this

theorem cancel_P71_left {X Y : Matrix (Fin 8) (Fin 8) ℤ} (h : P71 * X = P71 * Y) : X = Y := by
  have := congrArg (adjugateP71 * ·) h
  simp only [← Matrix.mul_assoc, adjugate_P71, Matrix.smul_mul, Matrix.one_mul] at this
  exact smul_right_injective _ (two_ne_zero : (2 : ℤ) ≠ 0) this

theorem extM_gram {σ : GL (Fin 8) ℤ} (hσ : σ ∈ Aut (ofMatrixZ K71)) :
    (extM σ)ᵀ * G * extM σ = G := by
  have h1 : P71ᵀ * ((extM σ)ᵀ * G * extM σ) * P71 = P71ᵀ * G * P71 := by
    calc P71ᵀ * ((extM σ)ᵀ * G * extM σ) * P71 = (extM σ * P71)ᵀ * G * (extM σ * P71) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = σ.valᵀ * (P71ᵀ * G * P71) * σ.val := by
          rw [extM_P71 hσ, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P71ᵀ * G * P71 := by rw [K71_eq, (mem_aut_iff_gram K71_transpose σ).mp hσ]
  have h2 : adjugateP71ᵀ * (P71ᵀ * ((extM σ)ᵀ * G * extM σ) * P71) * adjugateP71 =
      adjugateP71ᵀ * (P71ᵀ * G * P71) * adjugateP71 := by rw [h1]
  have e : ∀ M : Matrix (Fin 8) (Fin 8) ℤ,
      adjugateP71ᵀ * (P71ᵀ * M * P71) * adjugateP71 = (4 : ℤ) • M := by
    intro M
    calc adjugateP71ᵀ * (P71ᵀ * M * P71) * adjugateP71 =
        (P71 * adjugateP71)ᵀ * M * (P71 * adjugateP71) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (4 : ℤ) • M := by
          rw [P71_adjugate, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_smul,
            Matrix.mul_one, smul_smul]; norm_num
  rw [e, e] at h2
  exact smul_right_injective _ (by norm_num : (4 : ℤ) ≠ 0) h2

/-- **The extension** `Aut(E₇ ⊥ A₁) → Aut(E₈)`. -/
def ext (σ : Aut (ofMatrixZ K71)) : Aut (ofMatrixZ G) :=
  ⟨⟨extM σ.1, extM (σ⁻¹).1,
    cancel_P71 (by rw [Matrix.mul_assoc, extM_P71 (σ⁻¹).2, ← Matrix.mul_assoc, extM_P71 σ.2,
      Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel, Units.val_one,
      Matrix.mul_one, Matrix.one_mul]),
    cancel_P71 (by rw [Matrix.mul_assoc, extM_P71 σ.2, ← Matrix.mul_assoc, extM_P71 (σ⁻¹).2,
      Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_inv, inv_mul_cancel, Units.val_one,
      Matrix.mul_one, Matrix.one_mul])⟩,
    (mem_aut_iff_gram (by decide) _).mpr (extM_gram σ.2)⟩

theorem ext_injective : Function.Injective ext := by
  intro σ τ h
  have h1 : extM σ.1 = extM τ.1 := congrArg (fun g : Aut (ofMatrixZ G) => g.1.val) h
  have h2 : P71 * σ.1.val = P71 * τ.1.val := by rw [← extM_P71 σ.2, ← extM_P71 τ.2, h1]
  exact Subtype.ext (Units.ext (cancel_P71_left h2))

/-! ### The stabilizer of the class of `r₀` -/

/-- `Aut(E₈)` acts on `E₈ / 2E₈`. -/
instance : MulAction (Aut (ofMatrixZ G)) (Fin 8 → ZMod 2) where
  smul g u := (g.1.val.map (Int.castRingHom (ZMod 2))) *ᵥ u
  one_smul u := by
    show ((1 : GL (Fin 8) ℤ).val.map (Int.castRingHom (ZMod 2))) *ᵥ u = u
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul g h u := by
    show ((g * h).1.val.map (Int.castRingHom (ZMod 2))) *ᵥ u =
      (g.1.val.map (Int.castRingHom (ZMod 2))) *ᵥ ((h.1.val.map (Int.castRingHom (ZMod 2))) *ᵥ u)
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.map_mul, mulVec_mulVec]

/-- The class of `r₀`. -/
def wbar : Fin 8 → ZMod 2 := fun i => (r0 i : ZMod 2)

theorem cast_mulVec (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    (M.map (Int.castRingHom (ZMod 2))) *ᵥ (fun i => (v i : ZMod 2)) =
    fun i => ((M *ᵥ v) i : ZMod 2) := by
  ext i; simp [mulVec, dotProduct]

/-- **`ext σ` fixes the class of `r₀`.** -/
theorem ext_fix (σ : Aut (ofMatrixZ K71)) : ext σ • wbar = wbar := by
  show ((extM σ.1).map (Int.castRingHom (ZMod 2))) *ᵥ (fun i => (r0 i : ZMod 2)) =
      fun i => (r0 i : ZMod 2)
  rw [cast_mulVec]
  rw [← P71_e7, mulVec_mulVec, extM_P71 σ.2, ← mulVec_mulVec]
  funext i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have : (P71 *ᵥ (σ.1.val *ᵥ e7v)) i - (P71 *ᵥ e7v) i = (P71 *ᵥ (σ.1.val *ᵥ e7v - e7v)) i := by
    rw [mulVec_sub]; simp
  rw [show (P71 *ᵥ e7v) i - (P71 *ᵥ (σ.1.val *ᵥ e7v)) i =
      -((P71 *ᵥ (σ.1.val *ᵥ e7v)) i - (P71 *ᵥ e7v) i) by
    ring, this, dvd_neg]
  simp only [mulVec, dotProduct, Pi.sub_apply]
  exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (fix_mod_two σ.2 e7v (Or.inl rfl) l) _

/-! ### The orbit of the class of `r₀` -/

/-- The simple reflection `sᵢ x = x − (G x)ᵢ eᵢ`. -/
def sM (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if a = i then G i b else 0)

theorem sM_sq : ∀ i, sM i * sM i = 1 := by decide

theorem sM_gram : ∀ i, (sM i)ᵀ * G * sM i = G := by decide

/-- The simple reflection as an automorphism of `E₈`. -/
def sAut (i : Fin 8) : Aut (ofMatrixZ G) :=
  ⟨⟨sM i, sM i, sM_sq i, sM_sq i⟩, (mem_aut_iff_gram (by decide) _).mpr (sM_gram i)⟩

/-- The vector modulo 2 with code `n = ∑ uᵢ 2ⁱ`. -/
def codeVector (n : ℕ) : Fin 8 → ZMod 2 := fun i => ((n / 2 ^ i.val % 2 : ℕ) : ZMod 2)

/-- The orbit of the class of `r₀`, as codes, with the BFS parents and reflections. -/
def orbit71 : List ℕ :=
  [82, 210, 146, 178, 162, 170, 168, 174, 172, 175, 173, 164, 165, 180, 161, 181, 148, 177, 149,
    212, 185, 145, 213, 84, 187, 153, 209, 85, 155, 137, 217, 81, 139, 219, 201, 89, 131, 203, 91,
    233, 73, 135, 195, 235, 75, 105, 134, 199, 227, 67, 107, 41, 198, 231, 71, 243, 99, 43, 230, 70,
    247, 103, 115, 35, 246, 102, 255, 119, 39, 51, 254, 118, 38, 253, 127, 55, 19, 252, 250, 126,
    54, 125, 63, 23, 248, 124, 122, 62, 22, 61, 31, 240, 120, 60, 58, 30, 29, 15, 224, 112, 56, 28,
    26, 14, 13, 192, 96, 48, 24, 12, 10, 5, 128, 64, 32, 16, 8, 4, 2, 1]
def par71 : List ℕ :=
  [0, 0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 8, 10, 11, 12, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 20, 21,
    22, 24, 25, 25, 26, 28, 28, 29, 30, 32, 32, 33, 34, 34, 36, 36, 37, 37, 39, 41, 41, 42, 42, 43,
    45, 46, 47, 47, 48, 48, 50, 52, 52, 53, 53, 55, 56, 58, 58, 60, 60, 61, 62, 64, 64, 65, 66, 66,
    67, 69, 70, 70, 70, 71, 73, 74, 75, 77, 77, 78, 79, 80, 81, 82, 84, 84, 85, 86, 87, 89, 90, 91,
    91, 92, 93, 94, 95, 96, 98, 98, 99, 100, 101, 102, 104, 105, 105, 106, 107, 108, 109, 110, 111]
def refl71 : List ℕ :=
  [0, 7, 6, 5, 4, 3, 1, 2, 2, 0, 0, 3, 3, 4, 2, 4, 5, 4, 5, 6, 3, 5, 6, 7, 1, 5, 6, 7, 5, 4, 6, 7,
    4, 6, 6, 7, 3, 6, 7, 5, 7, 2, 6, 5, 7, 7, 0, 6, 5, 7, 7, 6, 6, 5, 7, 4, 7, 6, 5, 7, 4, 7, 7, 6,
    4, 7, 3, 7, 6, 6, 3, 7, 6, 1, 7, 6, 5, 1, 2, 7, 6, 7, 6, 5, 2, 7, 7, 6, 5, 6, 5, 3, 7, 6, 6, 5,
    5, 4, 4, 7, 6, 5, 5, 4, 4, 5, 7, 6, 5, 4, 4, 3, 6, 7, 6, 5, 4, 3, 3, 2]

set_option maxRecDepth 100000 in
theorem orbit71_tree : codeVector (orbit71.getD 0 0) = wbar ∧ ∀ k < 120, 0 < k →
    par71.getD k 0 < k ∧ ((sM ⟨refl71.getD k 0 % 8, Nat.mod_lt _ (by norm_num)⟩).map
      (Int.castRingHom (ZMod 2))) *ᵥ
      codeVector (orbit71.getD (par71.getD k 0) 0) = codeVector (orbit71.getD k 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orbit71_nodup : ((List.range 120).map fun k => codeVector (orbit71.getD k 0)).Nodup := by
  decide +kernel

theorem orbit71_mem : ∀ k < 120, codeVector (orbit71.getD k 0) ∈
    MulAction.orbit (Aut (ofMatrixZ G)) wbar := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [orbit71_tree.1]; exact MulAction.mem_orbit_self _
  · obtain ⟨hp, he⟩ := orbit71_tree.2 k hk hpos
    obtain ⟨g, hg⟩ := ih _ hp (by omega)
    refine ⟨sAut ⟨refl71.getD k 0 % 8, Nat.mod_lt _ (by norm_num)⟩ * g, ?_⟩
    change g • wbar = _ at hg
    change (sAut ⟨refl71.getD k 0 % 8, Nat.mod_lt _ (by norm_num)⟩ * g) • wbar = _
    rw [mul_smul, hg, ← he]
    rfl

/-- **The stabilizer of the class of `r₀` has at most `|Aut(E₈)| / 120` elements.** -/
theorem card_stab_le : Nat.card (MulAction.stabilizer (Aut (ofMatrixZ G)) wbar) ≤ 5806080 := by
  classical
  have hfin : Finite (Aut (ofMatrixZ G)) :=
      Nat.finite_of_card_ne_zero (by rw [E8A2.card_aut_G]; norm_num)
  let _ : Fintype (Aut (ofMatrixZ G)) := Fintype.ofFinite _
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Aut (ofMatrixZ G)) wbar
  simp only [Fintype.card_eq_nat_card] at hos
  rw [E8A2.card_aut_G] at hos
  have horb : 120 ≤ Nat.card (MulAction.orbit (Aut (ofMatrixZ G)) wbar) := by
    set F := ((List.range 120).map fun k => codeVector (orbit71.getD k 0)).toFinset
    have hsub : (F : Set (Fin 8 → ZMod 2)) ⊆ MulAction.orbit (Aut (ofMatrixZ G)) wbar := by
      intro x hx
      simp only [F, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact orbit71_mem k hk
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup orbit71_nodup, List.length_map,
      List.length_range] at h1
    rwa [Nat.card_coe_set_eq]
  nlinarith

/-- **`|Aut(E₇ ⊥ A₁)| ≤ 5806080`.** -/
theorem card_aut_K71_le : Nat.card (Aut (ofMatrixZ K71)) ≤ 5806080 := by
  have hfin : Finite (Aut (ofMatrixZ G)) :=
      Nat.finite_of_card_ne_zero (by rw [E8A2.card_aut_G]; norm_num)
  have : Finite (MulAction.stabilizer (Aut (ofMatrixZ G)) wbar) := inferInstance
  refine (Nat.card_le_card_of_injective (fun σ => (⟨ext σ, ext_fix σ⟩ :
    MulAction.stabilizer (Aut (ofMatrixZ G)) wbar)) fun σ τ h => ext_injective
    ?_).trans card_stab_le
  exact congrArg Subtype.val h

theorem finite_aut_K71 : Finite (Aut (ofMatrixZ K71)) :=
  have : Finite (Aut (ofMatrixZ G)) :=
      Nat.finite_of_card_ne_zero (by rw [E8A2.card_aut_G]; norm_num)
  Finite.of_injective (fun σ => (⟨ext σ, ext_fix σ⟩ :
    MulAction.stabilizer (Aut (ofMatrixZ G)) wbar))
    fun σ τ h => ext_injective (congrArg Subtype.val h)

theorem K71_block : K71 = blockMat Classification.Sufficiency7.G7 0 0 Cores.c2.A := by
  decide +kernel

/-- **`|Aut(E₇)| ≤ 2903040`**: `Aut(E₇) × Aut(A₁)` embeds in `Aut(E₇ ⊥ A₁)`. -/
theorem card_aut_G7_le : Nat.card (Aut (ofMatrixZ Classification.Sufficiency7.G7)) ≤ 2903040 := by
  have hfin := finite_aut_K71
  rw [K71_block] at hfin
  have h := Nat.card_le_card_of_injective _
      (E8A2.autMap2_injective Classification.Sufficiency7.G7 Cores.c2.A)
  rw [Nat.card_prod, Cores.c2.card_aut_A] at h
  have h2 := card_aut_K71_le
  rw [K71_block] at h2
  have h3 := le_trans h h2
  omega

end KimKimOh.E7A1
