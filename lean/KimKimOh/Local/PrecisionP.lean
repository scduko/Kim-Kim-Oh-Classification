import KimKimOh.Local.Precision

/-!
# `lem:local-precision` at an odd prime

`Local.Precision` proves the lifting at 3 through Newton's method with `J E = 3`. The argument works
for any element `q` with `qᴷ = 0` in place of `3` (`exists_represents_zmod`), and so at every odd
prime `p` (`locallyRepresents_of_precision_odd`): if `J E = p` for a symmetric `E` over every
`ZMod pᴷ`, `Xᵀ Y ≡ 1 (mod p)` and `C ≡ Xᵀ J X (mod p²)`, then `J` represents `C` over `ℤ_p`.
-/

namespace KimKimOh.Local.PrecisionP

open Matrix KimKimOh.Local.OddPrime KimKimOh.Local.Precision

variable {R : Type*} [CommRing R] {n m : ℕ}

theorem exists_right_inv (q : R) (K : ℕ) (h3 : q ^ K = 0) (A : Matrix (Fin m) (Fin m) R) :
    ∃ S : Matrix (Fin m) (Fin m) R, (1 + q • A) * S = 1 := by
  refine ⟨∑ i ∈ Finset.range K, ((-q) • A) ^ i, ?_⟩
  have hg := mul_geom_sum ((-q) • A) K
  have hK : ((-q) • A) ^ K = 0 := by
    rw [smul_pow, neg_pow, h3, mul_zero, zero_smul]
  rw [hK, zero_sub] at hg
  have e : (1 + q • A) = -((-q) • A - 1) := by
    rw [neg_sub, neg_smul, sub_neg_eq_add, add_comm]
  rw [e, neg_mul, hg, neg_neg]

/-- **The Newton step at `q`.** If `J E = q`, `Xᵀ Y = 1` and `C - Xᵀ J X = 3ᵐ W` with `m ≥ 2`, then
`X' = X + q^(m-1) E Y W / 2` has error `C - X'ᵀ J X'` divisible by `q^(m+1)` and still
`X'ᵀ Y ≡ 1 (mod q)`. -/
theorem newton_step (q : R) (J E : Matrix (Fin n) (Fin n) R) (hJ : Jᵀ = J) (hE : Eᵀ = E)
    (hJE : J * E = q • 1) (i2 : R) (hi2 : 2 * i2 = 1) (C : Matrix (Fin m) (Fin m) R)
    (hC : Cᵀ = C) (X Y : Matrix (Fin n) (Fin m) R) (hXY : Xᵀ * Y = 1) (k : ℕ)
    (W : Matrix (Fin m) (Fin m) R) (hW : C - Xᵀ * J * X = q ^ (k + 2) • W) :
    ∃ (X' : Matrix (Fin n) (Fin m) R) (W' B : Matrix (Fin m) (Fin m) R),
      C - X'ᵀ * J * X' = q ^ (k + 3) • W' ∧ X'ᵀ * Y = 1 + q • B := by
  set c : R := q ^ (k + 1) * i2 with hc
  set V : Matrix (Fin n) (Fin m) R := E * Y * W with hV
  set Δ : Matrix (Fin n) (Fin m) R := c • V with hΔ
  -- the linear terms
  have hA : Xᵀ * J * V = q • W := by
    calc Xᵀ * J * V = Xᵀ * (J * E) * Y * W := by simp only [hV, Matrix.mul_assoc]
      _ = q • (Xᵀ * Y * W) := by
        rw [hJE]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = q • W := by rw [hXY, Matrix.one_mul]
  have h1 : Xᵀ * J * Δ = (c * q) • W := by rw [hΔ, Matrix.mul_smul, hA, smul_smul]
  have h2 : Δᵀ * J * X = (c * q) • Wᵀ := by
    have : Δᵀ * J * X = (Xᵀ * J * Δ)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hJ, Matrix.mul_assoc]
    rw [this, h1, transpose_smul]
  have hWt : q ^ (k + 2) • Wᵀ = q ^ (k + 2) • W := by
    rw [← transpose_smul, ← hW, transpose_sub, hC, transpose_mul, transpose_mul,
      transpose_transpose, hJ, Matrix.mul_assoc]
  have hc3 : c * q = i2 * q ^ (k + 2) := by rw [hc]; ring
  have hlin : Xᵀ * J * Δ + Δᵀ * J * X = C - Xᵀ * J * X := by
    rw [h1, h2, hc3, ← smul_smul, ← smul_smul, ← smul_add, hWt, ← two_smul R, smul_smul,
      mul_comm i2 2, hi2, one_smul, hW]
  -- the quadratic term
  have hB : Vᵀ * J * V = q • (Wᵀ * Yᵀ * E * Y * W) := by
    calc Vᵀ * J * V = Wᵀ * Yᵀ * E * (J * E) * Y * W := by
          rw [hV, transpose_mul, transpose_mul, hE]; simp only [Matrix.mul_assoc]
      _ = q • (Wᵀ * Yᵀ * E * Y * W) := by
          rw [hJE]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h3 : Δᵀ * J * Δ = (c * c * q) • (Wᵀ * Yᵀ * E * Y * W) := by
    rw [hΔ, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB,
      smul_smul]
  refine ⟨X + Δ, (-(q ^ k * i2 * i2)) • (Wᵀ * Yᵀ * E * Y * W),
    (q ^ k * i2) • (Vᵀ * Y), ?_, ?_⟩
  · have hexp : (X + Δ)ᵀ * J * (X + Δ) =
        Xᵀ * J * X + (Xᵀ * J * Δ + Δᵀ * J * X) + Δᵀ * J * Δ := by
      rw [transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hexp, hlin, h3, smul_smul]
    have e : ∀ (A Q : Matrix (Fin m) (Fin m) R), C - (A + (C - A) + Q) = -Q := by
      intro A Q; abel
    rw [e, ← neg_smul]
    congr 1
    rw [hc]; ring
  · rw [transpose_add, Matrix.add_mul, hXY, hΔ, transpose_smul, Matrix.smul_mul, smul_smul]
    congr 2
    rw [hc]; ring

/-- **Newton's method at `q`.** If `qᴷ = 0`, `J E = q`, `Xᵀ Y = 1` and `C ≡ Xᵀ J X` modulo `q²`,
then `J` represents `C` exactly. -/
theorem exists_represents_zmod (q : R) (K : ℕ) (h3 : q ^ K = 0) (J E : Matrix (Fin n) (Fin n) R)
    (hJ : Jᵀ = J) (hE : Eᵀ = E) (hJE : J * E = q • 1) (i2 : R) (hi2 : 2 * i2 = 1)
    (C : Matrix (Fin m) (Fin m) R) (hC : Cᵀ = C) (X Y : Matrix (Fin n) (Fin m) R)
    (hXY : Xᵀ * Y = 1) (W : Matrix (Fin m) (Fin m) R) (hW : C - Xᵀ * J * X = q ^ 2 • W) :
    ∃ X' : Matrix (Fin n) (Fin m) R, X'ᵀ * J * X' = C := by
  have step : ∀ N : ℕ, ∃ (X' Y' : Matrix (Fin n) (Fin m) R) (W' : Matrix (Fin m) (Fin m) R),
      X'ᵀ * Y' = 1 ∧ C - X'ᵀ * J * X' = q ^ (N + 2) • W' := by
    intro N
    induction N with
    | zero => exact ⟨X, Y, W, hXY, hW⟩
    | succ N ih =>
      obtain ⟨X', Y', W', hXY', hW'⟩ := ih
      obtain ⟨X'', W'', B, hW'', hB⟩ :=
        newton_step q J E hJ hE hJE i2 hi2 C hC X' Y' hXY' N W' hW'
      obtain ⟨S, hS⟩ := exists_right_inv q K h3 B
      refine ⟨X'', Y' * S, W'', ?_, hW''⟩
      rw [← Matrix.mul_assoc, hB, hS]
  obtain ⟨X', -, W', -, hW'⟩ := step K
  refine ⟨X', ?_⟩
  rw [pow_add, h3, zero_mul, zero_smul, sub_eq_zero] at hW'
  exact hW'.symm

/-- `2` is invertible modulo `pᴷ` for an odd prime `p`. -/
theorem two_mul_inv_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : ℕ) :
    (2 : ZMod (p ^ K)) * (((p ^ K + 1) / 2 : ℕ) : ZMod (p ^ K)) = 1 := by
  have hodd : (p ^ K + 1) % 2 = 0 := by
    have h1 : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    rw [Nat.add_mod, Nat.pow_mod, h1]; simp
  have h : (2 * ((p ^ K + 1) / 2) : ℕ) = p ^ K + 1 := by omega
  have := congrArg (fun t : ℕ => (t : ZMod (p ^ K))) h
  push_cast at this
  have hp0 : ((p : ZMod (p ^ K))) ^ K = 0 := by exact_mod_cast ZMod.natCast_self (p ^ K)
  rw [this, hp0, zero_add]

/-- **`lem:local-precision` at an odd prime `p`.** Let `J` be symmetric with `J E = p` for a
symmetric `E` over every `ZMod pᴷ`, let `Xᵀ Y ≡ 1 (mod p)`, and let `C ≡ Xᵀ J X (mod p²)`. Then
`J` represents `C` over `ℤ_p`. -/
theorem locallyRepresents_of_precision_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (J : Matrix (Fin n) (Fin n) ℤ) (hJ : Jᵀ = J)
    (hE : ∀ K : ℕ, ∃ E : Matrix (Fin n) (Fin n) (ZMod (p ^ K)), Eᵀ = E ∧
      J.map (Int.castRingHom (ZMod (p ^ K))) * E = (p : ZMod (p ^ K)) • 1)
    (X Y : Matrix (Fin n) (Fin m) ℤ)
    (hY : ∀ i j, (p : ℤ) ∣ (Xᵀ * Y - (1 : Matrix (Fin m) (Fin m) ℤ)) i j)
        (C : Matrix (Fin m) (Fin m) ℤ)
    (hC : Cᵀ = C) (hp2' : ∀ i j, ((p : ℤ) ^ 2) ∣ (C - Xᵀ * J * X) i j) :
        LocallyRepresents J C p := by
  intro K
  set φ := Int.castRingHom (ZMod (p ^ K))
  obtain ⟨E, hEs, hJE⟩ := hE K
  obtain ⟨A, hA⟩ := exists_smul_of_dvd hY
  obtain ⟨W, hW⟩ := exists_smul_of_dvd hp2'
  have hpK : ((p : ZMod (p ^ K))) ^ K = 0 := by exact_mod_cast ZMod.natCast_self (p ^ K)
  obtain ⟨S, hS⟩ := exists_right_inv (p : ZMod (p ^ K)) K hpK (A.map φ)
  have hXY : (X.map φ)ᵀ * (Y.map φ) = 1 + (p : ZMod (p ^ K)) • A.map φ := by
    rw [← transpose_map, ← Matrix.map_mul, show Xᵀ * Y = 1 + (p : ℤ) • A by rw [← hA]; abel]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, map_natCast]
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  have hCW : C.map φ - (X.map φ)ᵀ * J.map φ * X.map φ = (p : ZMod (p ^ K)) ^ 2 • W.map φ := by
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub φ), hW]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
  obtain ⟨X', hX'⟩ :=
    exists_represents_zmod (p : ZMod (p ^ K)) K hpK (J.map φ) E
        (by rw [← transpose_map, hJ]) hEs hJE
    _ (two_mul_inv_odd p hp hp2 K) (C.map φ) (by rw [← transpose_map, hC]) (X.map φ) (Y.map φ * S)
    (by rw [← Matrix.mul_assoc, hXY, hS]) (W.map φ) hCW
  have := NeZero.of_pos (pow_pos hp.pos K)
  refine ⟨liftZMod X', ?_⟩
  have key := (dvd_sub_iff_map_eq (n := p ^ K) (A := (liftZMod X')ᵀ * J * liftZMod X')
    (B := C)).mpr (by
      simp only [Matrix.map_mul, transpose_map, map_liftZMod]
      exact hX')
  intro i j
  exact_mod_cast key i j

end KimKimOh.Local.PrecisionP
