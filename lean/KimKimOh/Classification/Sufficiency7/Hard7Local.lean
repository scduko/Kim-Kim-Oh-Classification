import KimKimOh.Genus.A2I7.Genus
import KimKimOh.Local.Hensel

/-!
# Local representations by `A₂ ⊥ I₇` at odd primes

* At a prime `p ≥ 5`, `A₂` represents `1` modulo `p` (`a2_one`: `u² + 3v² = 2` has a solution in
  `𝔽_p`, `FiniteField.exists_root_sum_quadratic`), so `A₂ ⊥ I₇` represents `I₈` over `ℤ_p`
  (`locallyRepresents_I8`): a seed modulo `p` (`Local.OddPrime.locallyRepresents_of_seed`).
* At `3`: `Φᵀ (A₂ ⊥ I₇) Φ ≡ I₈ + 2J (mod 3)` for a fixed `Φ` (`phi3_gram`). If the columns of `Z`
  add up to `0` modulo 3, then `(ΦZ)ᵀ (A₂ ⊥ I₇) (ΦZ) ≡ Zᵀ Z`, and if `det (Zᵀ Z)` is prime to 3 this
  is a seed (`locallyRepresents_three`).
-/

open Matrix Polynomial

namespace KimKimOh.Classification.Sufficiency7

open Local A2I7

/-- **`A₂` represents `1` modulo `p`**, `p ≠ 2, 3`. -/
theorem a2_one (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ∃ a b : ZMod p, 2 * (a ^ 2 - a * b + b ^ 2) = 1 := by
  have hp := (Fact.out : p.Prime)
  have h2' : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h3' : (3 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]; exact Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod p)
    (f := X ^ 2) (g := C 3 * X ^ 2 - C 2) (by simp) (by compute_degree!) hodd
  simp only [eval_pow, eval_X, eval_sub, eval_mul, eval_C] at huv
  refine ⟨(u + v) * 2⁻¹, v, ?_⟩
  have hi : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2'
  linear_combination (2⁻¹ : ZMod p) * huv +
    ((2⁻¹ : ZMod p) * u ^ 2 + 2 * 2⁻¹ * u * v + (2⁻¹ - 2) * v ^ 2 + 1) * hi

theorem gA2I7_transpose : gA2I7ᵀ = gA2I7 := by decide +kernel

/-- **`A₂ ⊥ I₇` represents `I₈` over `ℤ_p`**, `p ≥ 5`. -/
theorem locallyRepresents_I8 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    LocallyRepresents gA2I7 (1 : Matrix (Fin 8) (Fin 8) ℤ) p := by
  obtain ⟨a, b, hab⟩ := a2_one p h2 h3
  refine OddPrime.locallyRepresents_of_seed h2 gA2I7_transpose (by simp) ?_
  set X : Matrix (Fin 9) (Fin 8) (ZMod p) := Matrix.of fun r c =>
    if (c : ℕ) = 0 then (if (r : ℕ) = 0 then a else if (r : ℕ) = 1 then b else 0)
    else if (r : ℕ) = c + 1 then 1 else 0
  have hX : Xᵀ * gA2I7.map (Int.castRingHom (ZMod p)) * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_succ, gA2I7]
    linear_combination hab
  refine ⟨X, Xᵀ, ?_, hX⟩
  rw [hX]; simp

/-- `Φ` with `Φᵀ (A₂ ⊥ I₇) Φ ≡ I₈ + 2J (mod 3)` (`scripts/classification/oh7/hard7_mats.py`). -/
def phi3 : Matrix (Fin 9) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, -1, -1, -1, -1; -1, -1, -1, -1, -1, -1, -1, 0; -1, -1, -1, -1, -1, -1, -1, -1;
    -1, -1, -1, -1, -1, 1, 1, 0; -1, -1, -1, -1, 1, -1, 1, 0; -1, -1, -1, -1, 1, 1, -1, 0;
    -1, -1, 1, 1, 0, 0, 0, 0; -1, 1, -1, 1, 0, 0, 0, 0; -1, 1, 1, -1, 0, 0, 0, 0]

theorem phi3_gram : (phi3ᵀ * gA2I7 * phi3).map (Int.castRingHom (ZMod 3)) =
    1 + (2 : ZMod 3) • Matrix.of fun (_ : Fin 8) (_ : Fin 8) => (1 : ZMod 3) := by
  decide +kernel

/-- **`p = 3`**: columns adding up to `0` modulo 3, and `det (Zᵀ Z)` prime to 3. -/
theorem locallyRepresents_three {n : ℕ} (Z : Matrix (Fin 8) (Fin n) ℤ)
    (hsum : ∀ j, (3 : ℤ) ∣ ∑ a, Z a j)
    (hdet : ¬ (3 : ℤ) ∣ (Zᵀ * Z).det) : LocallyRepresents gA2I7 (Zᵀ * Z) 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine OddPrime.locallyRepresents_of_seed (by norm_num) gA2I7_transpose
    (by rw [transpose_mul, transpose_transpose]) ?_
  set f := Int.castRingHom (ZMod 3)
  set M := (Zᵀ * Z).map f
  have hJ : (Z.map f)ᵀ * (Matrix.of fun (_ : Fin 8) (_ : Fin 8) => (1 : ZMod 3)) * Z.map f = 0 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, map_apply, of_apply, mul_one, Matrix.zero_apply]
    have : ∑ a, ((Z a i : ℤ) : ZMod 3) = 0 := by
      rw [← Int.cast_sum]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (hsum i)
    simp [f, this]
  have hX : ((phi3 * Z).map f)ᵀ * gA2I7.map f * (phi3 * Z).map f = M := by
    have h1 : ((phi3 * Z).map f)ᵀ * gA2I7.map f * (phi3 * Z).map f =
        (Z.map f)ᵀ * (phi3ᵀ * gA2I7 * phi3).map f * Z.map f := by
      simp only [Matrix.map_mul, transpose_map, transpose_mul, Matrix.mul_assoc]
    rw [h1, phi3_gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, hJ,
      smul_zero, add_zero, ← transpose_map, ← Matrix.map_mul]
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, show M.det = f (Zᵀ * Z).det by rw [RingHom.map_det]; rfl, eq_intCast]
    exact fun h => hdet ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
  refine ⟨(phi3 * Z).map f, M⁻¹ * ((phi3 * Z).map f)ᵀ, ?_, ?_⟩
  · rw [hX]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (gA2I7.map f), hX,
      Matrix.nonsing_inv_mul _ hM]

end KimKimOh.Classification.Sufficiency7
