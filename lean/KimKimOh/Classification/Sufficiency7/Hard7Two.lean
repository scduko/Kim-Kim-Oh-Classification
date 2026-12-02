import KimKimOh.Classification.Sufficiency7.Hard7Local
import KimKimOh.Classification.Sufficiency7.A2I8Case

/-!
# Local representations by `A₂ ⊥ I₇` at 2

Let `L = {x ∈ ℤ⁸ : x₀ + ⋯ + x₆ even} = D₇ ⊥ ℤ e₇`, with basis `nL` (`nL mL = 2`,
`mL ≡ cL ⊗ s₇ (mod 2)`, `s₇ = standardK 7`). A fixed `Φ` (`phi2`) is an isometry of `L` into
`A₂ ⊥ I₇` modulo 8: `Φᵀ (A₂ ⊥ I₇) Φ = nLᵀ nL + 4 (U + Uᵀ)` (`phi2_gram`). If the columns of `Z` lie
in `L`, then `Z = nL Y` (`exists_lift`) and `X = Φ Y` satisfies `Xᵀ (A₂ ⊥ I₇) X ≡ Zᵀ Z` modulo 4,
and modulo 8 on the diagonal. If `det (Zᵀ Z)` is odd, `C = Φ Y adj (Zᵀ Z)` gives
`Xᵀ (A₂ ⊥ I₇) C ≡ 1 (mod 2)`, and Hensel's lemma applies (`locallyRepresents_two`). The matrices
come from `scripts/classification/oh7/hard7_mats.py`.
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

open Local A2I7

/-- A basis of `L = D₇ ⊥ ℤ e₇`: `eₐ - eₐ₊₁` (`a < 6`), `e₅ + e₆`, `e₇`. -/
def nL : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0, 0, 0;
    0, 0, -1, 1, 0, 0, 0, 0;
    0, 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, 0, -1, 1, 1, 0; 0, 0, 0, 0, 0, -1, 1, 0; 0, 0, 0,
    0, 0, 0, 0, 1]

/-- `2 nL⁻¹`. -/
def mL : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0; 2, 2, 0, 0, 0, 0, 0, 0; 2, 2, 2, 0, 0, 0, 0, 0; 2, 2, 2, 2, 0, 0, 0, 0;
    2, 2, 2, 2, 2, 0, 0, 0; 1, 1, 1, 1, 1, 1, -1, 0; 1, 1, 1, 1, 1, 1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 2]

def cL : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 1, 0]

theorem nL_mL : nL * mL = (2 : ℤ) • 1 := by decide +kernel

theorem mL_mod : ∀ i a, (2 : ℤ) ∣ mL i a - cL i * standardK 7 a := by decide +kernel

/-- An isometry of `L` into `A₂ ⊥ I₇` modulo 8. -/
def phi2 : Matrix (Fin 9) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, -1, -1, -1, -1; -1, -1, -1, -1, -1, -1, -1, 2; -1, -1, -1, -1, -1, 0, 0, 0;
    -1, -1, -1, -1, 0, -1, 1, 2; -1, -1, 0, 0, -1, 0, 2, 2; -1, 0, 2, 0, 0, 1, 1, 1;
    0, 0, -1, -1, 1, 2, 0, 0; 0, 2, 0, -1, -1, -1, -1, -1; 2, -1, 1, 2, 2, 1, 1, 1]

/-- The error of `phi2`, divided by 4 and split as `U + Uᵀ`. -/
def uL : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 2, 2, 1, 0, -1; 0, 1, 1, 0, 0, 0, -1, -2; 0, 0, 1, 2, 1, 1, 1, 0;
    0, 0, 0, 1, 2, 1, 1, 0;
    0, 0, 0, 0, 1, 2, 1, 0; 0, 0, 0, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 1, 2; 0, 0, 0, 0, 0, 0, 0, 3]

theorem phi2_gram : phi2ᵀ * gA2I7 * phi2 = nLᵀ * nL + (4 : ℤ) • (uL + uLᵀ) := by decide +kernel

/-- **`p = 2`**: the columns of `Z` lie in `L`, and `det (Zᵀ Z)` is odd. -/
theorem locallyRepresents_two {n : ℕ} (Z : Matrix (Fin 8) (Fin n) ℤ)
    (hsum : ∀ j, (2 : ℤ) ∣ ∑ a, standardK 7 a * Z a j)
    (hdet : ¬ (2 : ℤ) ∣ (Zᵀ * Z).det) : LocallyRepresents gA2I7 (Zᵀ * Z) 2 := by
  obtain ⟨Y, hY⟩ := exists_lift (by norm_num) nL_mL mL_mod Z hsum
  set A := Yᵀ * uL * Y
  have hG : (phi2 * Y)ᵀ * gA2I7 * (phi2 * Y) = Zᵀ * Z + (4 : ℤ) • (A + Aᵀ) := by
    calc (phi2 * Y)ᵀ * gA2I7 * (phi2 * Y) = Yᵀ * (phi2ᵀ * gA2I7 * phi2) * Y := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [phi2_gram, ← hY]
          simp only [A, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hodd : (2 : ℤ) ∣ (Zᵀ * Z).det - 1 := by omega
  refine hensel_two gA2I7 gA2I7_transpose (Zᵀ * Z) (by rw [transpose_mul, transpose_transpose])
    (phi2 * Y) (phi2 * Y * (Zᵀ * Z).adjugate) (fun i j => ?_) (fun i => ?_) (fun i j => ?_)
  · rw [hG, Matrix.add_apply, add_sub_cancel_left]
    exact Dvd.intro _ rfl
  · rw [hG, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, Matrix.add_apply,
      transpose_apply, smul_eq_mul]
    exact ⟨A i i, by ring⟩
  · have h : (phi2 * Y)ᵀ * gA2I7 * (phi2 * Y * (Zᵀ * Z).adjugate) =
        (Zᵀ * Z).det • 1 + (4 : ℤ) • ((A + Aᵀ) * (Zᵀ * Z).adjugate) := by
      rw [← Matrix.mul_assoc, hG, Matrix.add_mul, mul_adjugate, Matrix.smul_mul]
    rw [h, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      show ∀ a b c : ℤ, a * c + b - c = (a - 1) * c + b from fun _ _ _ => by ring]
    exact dvd_add (dvd_mul_of_dvd_left hodd _) (dvd_mul_of_dvd_left (by norm_num) _)

end KimKimOh.Classification.Sufficiency7
