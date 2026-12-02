import KimKimOh.Genus.I8A1.Genus
import KimKimOh.Classification.LatticesE

/-!
# `E₇g`: no vectors of norm 1, and `|Aut(E₇g)| ≤ 2·|Aut(E₇)| = 5806080`

`E₇g = gluedE7` has Gram matrix `G8`: the Cartan matrix `Classification.Sufficiency7.G7` of `E₇`
(coordinates 0–6, Bourbaki labelling) extended by a vector `v` (coordinate 7) with `Q(v) = 3`,
`B(v, α₇) = 1` and `v ⊥ α₁, …, α₆` (`det G8 = 3`). For `x = y + k v` (`y ∈ E₇`, `k = x₇`),
`Q(x) = Q(y) + 2k y₆ + 3k²` (`norm_G8`) and `4 Q(x) = Q(2y + kω) + 6k²` (`norm_G8_four`), with
`ω = (2, 3, 4, 6, 5, 4, 3) = 2ω₇` (`G7 ω = 2e₆`); so the coset `ω₇ + E₇` has minimum `3/2`. As
`Q(2y + kω) ≥ 0` and `Q(y)` is even:
* `E₇g` has no vector of norm `1` (`G8_ne_one`): `Q(x) = 1` forces `k` odd and `6k² ≤ 4`;
* the vectors of norm `2` of `E₇g` lie in `E₇` (`last_eq_zero`): `Q(x) = 2` forces `k` even and
  `6k² ≤ 8`.

So an automorphism `σ` of `E₇g` maps the simple roots `e₀, …, e₆` into `E₇`: the bottom-left block
of `σ` vanishes (`aut_last`), and the top-left `7 × 7` block is an automorphism `res σ` of `E₇`
(`top_mul`, with the same for `σ⁻¹`). The map `σ ↦ (res σ, σ₇₇ = 1)` into `Aut(E₇) × Bool` is
injective (`resB_injective`): `σ₇₇ = ±1`, and an automorphism `ρ = τ⁻¹σ` with trivial restriction
and `ρ₇₇ = 1` is the identity (`eq_one_of_top`), since its last column `(x, 1)` satisfies `G7 x = 0`
(from `ρᵀ G8 ρ = G8`). Hence `|Aut(E₇g)| ≤ 2·2903040 = 5806080` (`card_aut_G8_le`, with
`I8A1.card_aut_G7`); this is the true order (`A2I7.card_aut_G8`).
-/

open Matrix

namespace KimKimOh.E7g

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass KimKimOh.Genera GramLattice

/-- The Gram matrix of `E₇g`. -/
def G8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, 1; 0, 0, 0, 0, 0, 0, 1, 3]

theorem gluedE7_gram : gluedE7.gram = G8 := rfl

theorem G8_transpose : G8ᵀ = G8 := by decide

theorem posDefGram_G8 : PosDefGram G8 :=
  posDefGram_of_real G8 G8_transpose (gluedE7_gram ▸ gluedE7.posDef)

theorem finite_aut_G8 : Finite (Aut (ofMatrixZ G8)) :=
  IntQF.PosDef.finite_aut (posDef_ofMatrixZ_of_posDefGram _ posDefGram_G8)

/-- The top-left block of `G8` is the Cartan matrix of `E₇`. -/
theorem G8_top : G8.submatrix Fin.castSucc Fin.castSucc = Classification.Sufficiency7.G7 := by
  decide

/-! ### Short vectors -/

/-- `Q(x) = Q(y) + 2k y₆ + 3k²`, `Q(y) = 2(…)`. -/
theorem norm_G8 (x : Fin 8 → ℤ) : x ⬝ᵥ (G8 *ᵥ x) =
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6) + 2 * x 6 * x 7 +
      3 * x 7 ^ 2 := by
  simp [G8, dotProduct, mulVec, Fin.sum_univ_succ]; ring

/-- `2y + kω`, `ω = 2ω₇`. -/
def zvec (x : Fin 8 → ℤ) : Fin 7 → ℤ :=
  ![2 * x 0 + 2 * x 7, 2 * x 1 + 3 * x 7, 2 * x 2 + 4 * x 7, 2 * x 3 + 6 * x 7, 2 * x 4 + 5 * x 7,
    2 * x 5 + 4 * x 7, 2 * x 6 + 3 * x 7]

/-- **`4 Q(x) = Q(2y + kω) + 6k²`.** -/
theorem norm_G8_four (x : Fin 8 → ℤ) :
    4 * (x ⬝ᵥ (G8 *ᵥ x)) = zvec x ⬝ᵥ (Classification.Sufficiency7.G7 *ᵥ zvec x) + 6 * x 7 ^ 2 := by
  rw [norm_G8]
  simp [zvec, Classification.Sufficiency7.G7, dotProduct, mulVec, Fin.sum_univ_succ]; ring

theorem six_sq_le (x : Fin 8 → ℤ) : 6 * x 7 ^ 2 ≤ 4 * (x ⬝ᵥ (G8 *ᵥ x)) := by
  rw [norm_G8_four]
  linarith [I8A1.posDefGram_G7.nonneg_int (zvec x)]

/-- **`E₇g` has no vector of norm `1`.** -/
theorem G8_ne_one (x : Fin 8 → ℤ) : x ⬝ᵥ (G8 *ᵥ x) ≠ 1 := by
  intro h
  have h6 := six_sq_le x
  have e := norm_G8 x
  rw [h] at h6 e
  have hk : x 7 ^ 2 = 0 := by nlinarith [sq_nonneg (x 7)]
  rw [hk] at e
  generalize x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 = t at e
  have : x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hk
  rw [this] at e
  omega

/-- **The vectors of norm `2` of `E₇g` lie in `E₇`.** -/
theorem last_eq_zero {x : Fin 8 → ℤ} (h : x ⬝ᵥ (G8 *ᵥ x) = 2) : x 7 = 0 := by
  have h6 := six_sq_le x
  have e := norm_G8 x
  rw [h] at h6 e
  have h1 : -1 ≤ x 7 := by nlinarith [sq_nonneg (x 7 + 1)]
  have h2 : x 7 ≤ 1 := by nlinarith [sq_nonneg (x 7 - 1)]
  generalize x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 = t at e
  generalize x 7 = k at e h1 h2 ⊢
  interval_cases k <;> omega

/-! ### The restriction to `E₇` -/

/-- The top-left `7 × 7` block. -/
def top (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  M.submatrix Fin.castSucc Fin.castSucc

theorem top_one : top 1 = 1 := by decide

theorem top_mul {A B : Matrix (Fin 8) (Fin 8) ℤ} (h : ∀ j : Fin 7, B (Fin.last 7) j.castSucc = 0) :
    top (A * B) = top A * top B := by
  ext i j
  simp only [top, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc, h j, mul_zero, add_zero]

theorem top_mul' {A B : Matrix (Fin 8) (Fin 8) ℤ} (h : ∀ i : Fin 7, A i.castSucc (Fin.last 7) = 0) :
    top (A * B) = top A * top B := by
  ext i j
  simp only [top, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc, h i, zero_mul, add_zero]

theorem last_last_mul {A B : Matrix (Fin 8) (Fin 8) ℤ}
    (h : ∀ j : Fin 7, A (Fin.last 7) j.castSucc = 0) :
    (A * B) (Fin.last 7) (Fin.last 7) = A (Fin.last 7) (Fin.last 7) *
    B (Fin.last 7) (Fin.last 7) := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [h, zero_mul, Finset.sum_const_zero, zero_add]

theorem single_norm : ∀ j : Fin 7,
    (Pi.single j.castSucc 1 : Fin 8 → ℤ) ⬝ᵥ (G8 *ᵥ Pi.single j.castSucc 1) = 2 := by
  decide

section Aut

variable {σ : GL (Fin 8) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G8))
include hσ

theorem gram_aut : σ.valᵀ * G8 * σ.val = G8 := (E7A1.mem_aut_iff_gram G8_transpose σ).mp hσ

/-- **The bottom-left block of an automorphism vanishes**: `σ eⱼ` has norm `2`, so it lies in `E₇`.
-/
theorem aut_last (j : Fin 7) : σ.val (Fin.last 7) j.castSucc = 0 := by
  have h := hσ (Pi.single j.castSucc 1)
  rw [eval_ofMatrixZ, eval_ofMatrixZ, Matrix.mulVec_single_one] at h
  exact last_eq_zero (h.trans (single_norm j))

/-- The restriction to `E₇` is an isometry of `E₇`. -/
theorem top_gram : (top σ.val)ᵀ * Classification.Sufficiency7.G7 * top σ.val =
    Classification.Sufficiency7.G7 := by
  have h := congrArg top (gram_aut hσ)
  rw [top_mul (aut_last hσ), top_mul' (fun i => aut_last hσ i)] at h
  rwa [top, top, top, ← Matrix.transpose_submatrix, G8_top] at h

end Aut

theorem inv_mem {σ : GL (Fin 8) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G8)) : σ⁻¹ ∈ Aut (ofMatrixZ G8) :=
  (Aut (ofMatrixZ G8)).inv_mem hσ

theorem top_mul_inv {σ : GL (Fin 8) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G8)) :
    top σ.val * top (σ⁻¹).val = 1 := by
  rw [← top_mul (aut_last (inv_mem hσ)), ← Units.val_mul, mul_inv_cancel, Units.val_one, top_one]

theorem top_inv_mul {σ : GL (Fin 8) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G8)) :
    top (σ⁻¹).val * top σ.val = 1 := by
  rw [← top_mul (aut_last hσ), ← Units.val_mul, inv_mul_cancel, Units.val_one, top_one]

/-- **The restriction** `Aut(E₇g) → Aut(E₇)`. -/
def res (σ : Aut (ofMatrixZ G8)) : Aut (ofMatrixZ Classification.Sufficiency7.G7) :=
  ⟨⟨top σ.1.val, top (σ.1⁻¹).val, top_mul_inv σ.2, top_inv_mul σ.2⟩,
    (E7A1.mem_aut_iff_gram (by decide) _).mpr (top_gram σ.2)⟩

/-- `σ₇₇ = ±1`. -/
theorem last_last_unit {σ : GL (Fin 8) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G8)) :
    σ.val (Fin.last 7) (Fin.last 7) = 1 ∨ σ.val (Fin.last 7) (Fin.last 7) = -1 := by
  have h := last_last_mul (A := (σ⁻¹).val) (B := σ.val) (aut_last (inv_mem hσ))
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one' h.symm |>.elim (fun h => Or.inl h.2)
      (fun h => Or.inr h.2)

/-- **An automorphism with trivial restriction and `ρ₇₇ = 1` is the identity.** Its last column
`(x, 1)` satisfies `G7 x = 0`. -/
theorem eq_one_of_top {ρ : GL (Fin 8) ℤ} (hρ : ρ ∈ Aut (ofMatrixZ G8)) (ht : top ρ.val = 1)
    (hl : ρ.val (Fin.last 7) (Fin.last 7) = 1) : ρ.val = 1 := by
  have hb := aut_last hρ
  have hcol : ∀ (a : Fin 7) (l : Fin 8), (ρ.valᵀ * G8) a.castSucc l = G8 a.castSucc l := by
    intro a l
    have e : ∀ m : Fin 7, ρ.val m.castSucc a.castSucc = if m = a then 1 else 0 := fun m => by
      have := congrFun (congrFun ht m) a
      simpa [top, Matrix.one_apply] using this
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.transpose_apply, hb, e, zero_mul, add_zero, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set x : Fin 7 → ℤ := fun a => ρ.val a.castSucc (Fin.last 7) with hx
  have hG : Classification.Sufficiency7.G7 *ᵥ x = 0 := by
    funext a
    have h := congrFun (congrFun (gram_aut hρ) a.castSucc) (Fin.last 7)
    rw [Matrix.mul_apply] at h
    simp only [hcol] at h
    rw [Fin.sum_univ_castSucc, hl, mul_one, add_eq_right] at h
    rw [← G8_top]
    simpa [mulVec, dotProduct, hx] using h
  have hx0 : x = 0 := by
    by_contra hne
    have := I8A1.posDefGram_G7.pos_int hne
    rw [hG, dotProduct_zero] at this
    exact lt_irrefl _ this
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · rw [hl, Matrix.one_apply_eq]
  · rw [hb b, Matrix.one_apply_ne (Fin.castSucc_ne_last b).symm]
  · rw [Matrix.one_apply_ne (Fin.castSucc_ne_last a)]
    exact congrFun hx0 a
  · have := congrFun (congrFun ht a) b
    simp only [top, Matrix.submatrix_apply] at this
    rw [this]
    simp only [Matrix.one_apply, Fin.castSucc_inj]

/-- The map `σ ↦ (res σ, σ₇₇ = 1)`. -/
def resB (σ : Aut (ofMatrixZ G8)) : Aut (ofMatrixZ Classification.Sufficiency7.G7) × Bool :=
  (res σ, decide (σ.1.val (Fin.last 7) (Fin.last 7) = 1))

theorem resB_injective : Function.Injective resB := by
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
  have h1 : res ⟨σ, hσ⟩ = res ⟨τ, hτ⟩ := congrArg Prod.fst h
  have h2 : decide (σ.val (Fin.last 7) (Fin.last 7) = 1) =
      decide (τ.val (Fin.last 7) (Fin.last 7) = 1) :=
    congrArg Prod.snd h
  have ht : top σ.val = top τ.val :=
      congrArg (fun g : Aut (ofMatrixZ Classification.Sufficiency7.G7) => g.1.val) h1
  have h77 : σ.val (Fin.last 7) (Fin.last 7) = τ.val (Fin.last 7) (Fin.last 7) := by
    have h2' := decide_eq_decide.mp h2
    rcases last_last_unit hσ with hs | hs <;> rcases last_last_unit hτ with ht' | ht'
    · rw [hs, ht']
    · rw [ht'] at h2'; exact absurd (h2'.mp hs) (by decide)
    · rw [hs] at h2'; exact absurd (h2'.mpr ht') (by decide)
    · rw [hs, ht']
  have hρ : τ⁻¹ * σ ∈ Aut (ofMatrixZ G8) := (Aut (ofMatrixZ G8)).mul_mem (inv_mem hτ) hσ
  have hone : (τ⁻¹ * σ).val = 1 := by
    refine eq_one_of_top hρ ?_ ?_
    · rw [Units.val_mul, top_mul (aut_last hσ), ht]
      exact top_inv_mul hτ
    · rw [Units.val_mul, last_last_mul (aut_last (inv_mem hτ)), h77]
      have h := last_last_mul (A := (τ⁻¹).val) (B := τ.val) (aut_last (inv_mem hτ))
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq, eq_comm] at h
  have : τ⁻¹ * σ = 1 := Units.ext hone
  exact Subtype.ext (inv_mul_eq_one.mp this).symm

/-- **`|Aut(E₇g)| ≤ 2·|Aut(E₇)| = 5806080`.** -/
theorem card_aut_G8_le : Nat.card (Aut (ofMatrixZ G8)) ≤ 5806080 := by
  have := I8A1.finite_aut_G7
  have h := Nat.card_le_card_of_injective resB resB_injective
  rw [Nat.card_prod, I8A1.card_aut_G7, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  omega

theorem card_aut_G8_pos : 0 < Nat.card (Aut (ofMatrixZ G8)) := by
  have := finite_aut_G8
  exact Nat.card_pos

end KimKimOh.E7g
