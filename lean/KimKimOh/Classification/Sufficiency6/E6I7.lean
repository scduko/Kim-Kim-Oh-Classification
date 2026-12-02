import KimKimOh.Classification.Sufficiency6.E7Forests
import KimKimOh.Classification.Sufficiency6.SumSquares
import KimKimOh.Classification.Sufficiency6.E7I6

/-!
# `E₆ ⊥ I₇` is 6-universal (Oh, Theorem 2.5)

A senary lattice `ℓ` is represented by `I₈ ⊥ A₁` or by `E₇ ⊥ I₂` (`I8A1.represents_I8A1_or_E7I2`).
In the first case it is a sum of squares (`sumOfSquares_E6I7`). In the second, `ℓ = m + Tᵀ T` with
`m = Aᵀ E₇ A`, and it suffices that `m` is represented by `E₆ ⊥ I₄` or is a sum of squares (`Nice`,
`nice_m7`), by induction on `|det m|`:

* `det m` even: `m` is represented by `I₈` (`represents_I8_of_even`, through `E₇ ⊂ E₈` and Kim–Oh's
  `exists_represents_I8'`).
* `3 ∣ det m`: a radical vector `c` of `m` modulo 3 gives `x = A c`. If `x ≢ 0 (mod 3)`, it is
  isotropic and the columns of `A` lie in `E₇_x`, represented by `E₆ ⊥ I₄` (`isotropic_host`).
  Otherwise `A U = A'' diag(1, …, 3, …, 1)` with `U` unimodular, and `det m = 9 det(A''ᵀ E₇ A'')`.
* `det m` prime to 6: a vector `x ≢ 0 (mod 3)` orthogonal to the columns of `A`. If it is isotropic,
  `E₆ ⊥ I₄` again. Otherwise `m` is represented by `⟨3⟩ ⊥ I₇` over every `ℤ_p`: at 3 by
  `anisotropic_host`, at 2 by `two_host` (with a covector `s` modulo 2 orthogonal to the columns of
  `A`, `s·r` odd by `two_dot`), and at `p ≥ 5` through `E₇ ⊃ E₆ ⊥ ⟨6⟩` and `⟨6⟩ → I₂`
  (`locallyRepresents_gE6I2_G7`). The genus of `⟨3⟩ ⊥ I₇` is `{⟨3⟩ ⊥ I₇, E₆ ⊥ I₂}`
  (`E6I2.represents_3I7_or_E6I2`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency6

open E6I2 (g3I7 gE6I2 g3I7_transpose gE6I2_transpose locallyRepresents_g3I7_gE6I2
  locallyRepresents_of_scaled
  adjugateP61 K61 G7_transpose)
open GramLattice Local Local.OddPrime

/-! ### Nice Gram matrices -/

/-- `m` is represented by `E₆ ⊥ I₄` or is a sum of squares. -/
def Nice (m : Matrix (Fin 6) (Fin 6) ℤ) : Prop :=
  (∃ (C : Matrix (Fin 6) (Fin 6) ℤ) (D : Matrix (Fin 4) (Fin 6) ℤ), Cᵀ * G6 * C + Dᵀ * D = m) ∨
    ∃ (N : ℕ) (W : Matrix (Fin N) (Fin 6) ℤ), Wᵀ * W = m

theorem Nice.conj {m : Matrix (Fin 6) (Fin 6) ℤ} (h : Nice m) (R : Matrix (Fin 6) (Fin 6) ℤ) :
    Nice (Rᵀ * m * R) := by
  rcases h with ⟨C, D, h⟩ | ⟨N, W, h⟩
  · exact Or.inl ⟨C * R, D * R, by
      rw [← h]; simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]⟩
  · exact Or.inr ⟨N, W * R, by rw [← h]; simp only [transpose_mul, Matrix.mul_assoc]⟩

theorem nice_of_PE {s : Fin 7 → ℤ} (h : Host 3 s PE) (A : Matrix (Fin 7) (Fin 6) ℤ)
    (hA : ∀ j, 3 ∣ ∑ a, s a * A a j) : Nice (Aᵀ * Classification.Sufficiency7.G7 * A) := by
  obtain ⟨G, Y, ⟨C, D, hCD⟩, hAY⟩ := h.lift (by norm_num) A hA
  exact Or.inl ⟨C * Y, D * Y, by
    rw [hAY, ← hCD]; simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]⟩

/-! ### Kernels modulo a prime -/

theorem det_map_cast {n : ℕ} (N : ℕ) (T : Matrix (Fin n) (Fin n) ℤ) :
    (T.map (Int.castRingHom (ZMod N))).det = (T.det : ZMod N) :=
  ((RingHom.map_det _ _).symm.trans (eq_intCast _ _))

/-- A vector `c` with `c k = 1` and `T c ≡ 0 (mod p)`, if `p ∣ det T`. -/
theorem exists_kernel {n : ℕ} (p : ℕ) [Fact p.Prime] (T : Matrix (Fin n) (Fin n) ℤ)
    (h : (p : ℤ) ∣ T.det) : ∃ (c : Fin n → ℤ) (k : Fin n), c k = 1 ∧ ∀ i, (p : ℤ) ∣ (T *ᵥ c) i := by
  classical
  have hdet : (T.map (Int.castRingHom (ZMod p))).det = 0 := by
    rw [det_map_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h'; push Not at h'; exact hv0 (funext h')
  set w := (v k)⁻¹ • v
  have hw : (T.map (Int.castRingHom (ZMod p))) *ᵥ w = 0 := by rw [mulVec_smul, hv, smul_zero]
  have hwk : w k = 1 := by simp [w, inv_mul_cancel₀ hk]
  refine ⟨fun i => ((w i).val : ℤ), k, ?_, fun i => ?_⟩
  · show ((w k).val : ℤ) = 1
    rw [hwk, ZMod.val_one, Nat.cast_one]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e : ((T *ᵥ fun i => ((w i).val : ℤ)) i : ZMod p) =
        ((T.map (Int.castRingHom (ZMod p))) *ᵥ w) i := by
      simp [mulVec, dotProduct]
    rw [e, hw]
    rfl

/-- If column `k` of `U` is `c` and `m c ≡ 0`, row `k` of `Uᵀ m U` is divisible by `p`. -/
theorem row_dvd {n : ℕ} {p : ℤ} (m : Matrix (Fin n) (Fin n) ℤ) (hm : mᵀ = m)
    (U : Matrix (Fin n) (Fin n) ℤ)
    (c : Fin n → ℤ) (k : Fin n) (hUk : ∀ a, U a k = c a) (hc : ∀ i, p ∣ (m *ᵥ c) i) (j : Fin n) :
    p ∣ (Uᵀ * m * U) k j := by
  have e : (Uᵀ * m * U) k j = ∑ x, (m *ᵥ c) x * U x j := by
    simp only [Matrix.mul_apply, transpose_apply, hUk, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show m a x = m x a by simpa using congrFun (congrFun hm x) a]
    ring
  rw [e]
  exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (hc x) _

/-- The identity with column `k` replaced by `c`. -/
def columnU {n : ℕ} (c : Fin n → ℤ) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  ((1 : Matrix (Fin n) (Fin n) ℤ).updateRow k c)ᵀ

theorem columnU_column {n : ℕ} (c : Fin n → ℤ) (k : Fin n) (a : Fin n) : columnU c k a k = c a := by
  simp [columnU, updateRow_self]

theorem det_U {n : ℕ} (c : Fin n → ℤ) (k : Fin n) (hk : c k = 1) : (columnU c k).det = 1 := by
  rw [columnU, det_transpose]
  have : c = ∑ i, c i • (1 : Matrix (Fin n) (Fin n) ℤ) i := by
    ext j; simp [Matrix.one_apply, Finset.sum_apply]
  rw [this, det_updateRow_sum, det_one, smul_eq_mul, mul_one]
  simpa [Matrix.one_apply, Finset.sum_apply] using hk

theorem U_adjugate {n : ℕ} (c : Fin n → ℤ) (k : Fin n) (hk : c k = 1) :
    columnU c k * (columnU c k).adjugate = 1 := by
  rw [mul_adjugate, det_U c k hk, one_smul]

/-! ### Even determinant -/

theorem G8_transpose : KimOh9.Gᵀ = KimOh9.G := by decide

/-- **An even sublattice of `E₈` of rank 6 and even determinant is represented by `I₈`.** -/
theorem represents_I8_of_even (Y : Matrix (Fin 8) (Fin 6) ℤ) (hev : 2 ∣ (Yᵀ * KimOh9.G * Y).det) :
    ∃ Z : Matrix (Fin 8) (Fin 6) ℤ, Zᵀ * Z = Yᵀ * KimOh9.G * Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := Yᵀ * KimOh9.G * Y
  have hm : mᵀ = m := by
    simp only [m, transpose_mul, transpose_transpose, G8_transpose, Matrix.mul_assoc]
  obtain ⟨c, k, hk, hc⟩ := exists_kernel 2 m (by exact_mod_cast hev)
  have hrow : ∀ j, 2 ∣ ((Y * columnU c k)ᵀ * KimOh9.G * (Y * columnU c k)) k j := by
    intro j
    have e : (Y * columnU c k)ᵀ * KimOh9.G * (Y * columnU c k) =
        (columnU c k)ᵀ * m * columnU c k := by
      simp only [m, transpose_mul, Matrix.mul_assoc]
    rw [e]
    exact row_dvd m hm _ c k (columnU_column c k) (fun i => by exact_mod_cast hc i) j
  obtain ⟨Z, hZ⟩ := KimOh9.exists_represents_I8' (Y * columnU c k) k hrow
  refine ⟨Z * (columnU c k).adjugate, ?_⟩
  calc (Z * (columnU c k).adjugate)ᵀ * (Z * (columnU c k).adjugate) =
      (columnU c k).adjugateᵀ * (Zᵀ * Z) * (columnU c k).adjugate := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = (columnU c k * (columnU c k).adjugate)ᵀ * m * (columnU c k * (columnU c k).adjugate) := by
        rw [hZ]; simp only [m, transpose_mul, Matrix.mul_assoc]
    _ = m := by rw [U_adjugate c k hk, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- `E₇ ⊂ E₈`: the simple roots `0, …, 6`. -/
def P87 : Matrix (Fin 8) (Fin 7) ℤ := Matrix.of fun i j => if i.val = j.val then 1 else 0

theorem P87_gram : P87ᵀ * KimOh9.G * P87 = Classification.Sufficiency7.G7 := by decide +kernel

theorem nice_of_even (A : Matrix (Fin 7) (Fin 6) ℤ)
    (h : 2 ∣ (Aᵀ * Classification.Sufficiency7.G7 * A).det) :
    Nice (Aᵀ * Classification.Sufficiency7.G7 * A) := by
  have e : (P87 * A)ᵀ * KimOh9.G * (P87 * A) = Aᵀ * Classification.Sufficiency7.G7 * A := by
    rw [← P87_gram]; simp only [transpose_mul, Matrix.mul_assoc]
  obtain ⟨Z, hZ⟩ := represents_I8_of_even (P87 * A) (by rwa [e])
  exact Or.inr ⟨8, Z, hZ.trans e⟩

/-! ### Vectors orthogonal to the columns modulo `p` -/

/-- **A nonzero vector modulo `p` orthogonal (for `Gm`) to the columns of `A`.** -/
theorem exists_orthogonal (p : ℕ) [Fact p.Prime] (A : Matrix (Fin 7) (Fin 6) ℤ)
    (Gm : Matrix (Fin 7) (Fin 7) ℤ) :
    ∃ v : Fin 7 → ZMod p, v ≠ 0 ∧ ∀ j, ∑ a,
    (v ᵥ* Gm.map (Int.castRingHom (ZMod p))) a * (A a j : ZMod p) = 0 := by
  set A' : Matrix (Fin 7) (Fin 7) (ZMod p) :=
      Matrix.of fun a j => Fin.lastCases 0 (fun j' => (A a j' : ZMod p)) j
  have hdet : (Gm.map (Int.castRingHom (ZMod p)) * A').det = 0 := by
    rw [det_mul]
    refine mul_eq_zero_of_right _ (det_eq_zero_of_column_eq_zero (Fin.last 6) fun a => ?_)
    simp only [A', of_apply, Fin.lastCases_last]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, fun j => ?_⟩
  have := congrFun hv (Fin.castSucc j)
  rw [← vecMul_vecMul] at this
  simpa [vecMul, dotProduct, A'] using this

/-- A lift of a vector modulo `p`. -/
def liftZ {p : ℕ} (v : Fin 7 → ZMod p) : Fin 7 → ℤ := fun i => ((v i).val : ℤ)

theorem cast_liftZ {p : ℕ} [NeZero p] (v : Fin 7 → ZMod p) :
    (fun i => (liftZ v i : ZMod p)) = v := by
  funext i; simp [liftZ]

/-- The orthogonality, over `ℤ`. -/
theorem orthogonal_dvd {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 7) (Fin 6) ℤ)
    (Gm : Matrix (Fin 7) (Fin 7) ℤ)
    (hGm : Gmᵀ = Gm) {v : Fin 7 → ZMod p}
    (hv : ∀ j, ∑ a, (v ᵥ* Gm.map (Int.castRingHom (ZMod p))) a * (A a j : ZMod p) = 0) (j : Fin 6) :
    (p : ℤ) ∣ ∑ a, (Gm *ᵥ liftZ v) a * A a j := by
  have key : ∀ a, (((Gm *ᵥ liftZ v) a : ℤ) : ZMod p) =
      (v ᵥ* Gm.map (Int.castRingHom (ZMod p))) a := by
    intro a
    simp only [mulVec, vecMul, dotProduct, Matrix.map_apply, liftZ, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, eq_intCast]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show Gm a b = Gm b a by simpa using congrFun (congrFun hGm b) a]
    ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hv j]
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [key]

/-! ### The local representations -/

/-- A representation modulo `p` of a nonsingular form is a seed. -/
theorem seed_of_det {p m n : ℕ} [Fact p.Prime] (K : Matrix (Fin m) (Fin m) (ZMod p))
    (T : Matrix (Fin n) (Fin n) (ZMod p)) (X : Matrix (Fin m) (Fin n) (ZMod p))
    (hX : Xᵀ * K * X = T)
    (hT : T.det ≠ 0) : Seed K T :=
  ⟨X, T⁻¹ * Xᵀ, hX, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hX,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT)]⟩

theorem map_gram (A : Matrix (Fin 7) (Fin 6) ℤ) (N : ℕ) :
    (Aᵀ * Classification.Sufficiency7.G7 * A).map (Int.castRingHom (ZMod N)) =
      (A.map (Int.castRingHom (ZMod N)))ᵀ *
        Classification.Sufficiency7.G7.map (Int.castRingHom (ZMod N)) *
        A.map (Int.castRingHom (ZMod N)) := by
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map]

theorem gram_symm (A : Matrix (Fin 7) (Fin 6) ℤ) : (Aᵀ * Classification.Sufficiency7.G7 * A)ᵀ =
    Aᵀ * Classification.Sufficiency7.G7 * A := by
  simp only [transpose_mul, transpose_transpose, G7_transpose, Matrix.mul_assoc]

/-- **At 3**, from a host with the property `P3`. -/
theorem local3_of_host {s : Fin 7 → ℤ} (h : Host 3 s P3) (A : Matrix (Fin 7) (Fin 6) ℤ)
    (hA : ∀ j, 3 ∣ ∑ a, s a * A a j) (hdet : ¬ 3 ∣ (Aᵀ * Classification.Sufficiency7.G7 * A).det) :
    LocallyRepresents g3I7 (Aᵀ * Classification.Sufficiency7.G7 * A) 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨G, Y, ⟨Ψ, E, hΨ⟩, hAY⟩ := h.lift (by norm_num) A hA
  have e : (Ψ * Y)ᵀ * g3I7 * (Ψ * Y) = Aᵀ * Classification.Sufficiency7.G7 * A +
      (3 : ℤ) • (Yᵀ * E * Y) := by
    calc
      (Ψ * Y)ᵀ * g3I7 * (Ψ * Y) = Yᵀ * (Ψᵀ * g3I7 * Ψ) * Y := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hΨ, hAY]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
  refine locallyRepresents_of_seed (by norm_num) g3I7_transpose (gram_symm A) ?_
  refine seed_of_det _ _ ((Ψ * Y).map (Int.castRingHom (ZMod 3))) ?_ ?_
  · rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, e, Matrix.map_add _ (map_add _),
      map_zsmul_cast,
      (ZMod.intCast_zmod_eq_zero_iff_dvd 3 3).mpr (by norm_num), zero_smul, add_zero]
  · rw [det_map_cast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdet

/-- **At 2**, from a host with the property `P2`. -/
theorem local2_of_host {s : Fin 7 → ℤ} (h : Host 2 s P2) (A : Matrix (Fin 7) (Fin 6) ℤ)
    (hA : ∀ j, 2 ∣ ∑ a, s a * A a j) (hdet : ¬ 2 ∣ (Aᵀ * Classification.Sufficiency7.G7 * A).det) :
    LocallyRepresents g3I7 (Aᵀ * Classification.Sufficiency7.G7 * A) 2 := by
  obtain ⟨G, Y, ⟨Ψ, U, hΨ⟩, hAY⟩ := h.lift (by norm_num) A hA
  set m := Aᵀ * Classification.Sufficiency7.G7 * A
  set B := Yᵀ * U * Y
  have hG : (Ψ * Y)ᵀ * g3I7 * (Ψ * Y) = m + (4 : ℤ) • (B + Bᵀ) := by
    calc
      (Ψ * Y)ᵀ * g3I7 * (Ψ * Y) = Yᵀ * (Ψᵀ * g3I7 * Ψ) * Y := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hΨ, hAY]
        simp only [B, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc]
  have hodd : (2 : ℤ) ∣ m.det - 1 := by omega
  refine hensel_two g3I7 g3I7_transpose m (gram_symm A) (Ψ * Y) (Ψ * Y * m.adjugate) (fun i j => ?_)
    (fun i => ?_) (fun i j => ?_)
  · rw [hG, Matrix.add_apply, add_sub_cancel_left]
    exact Dvd.intro _ rfl
  · rw [hG, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, Matrix.add_apply,
      transpose_apply,
      smul_eq_mul]
    exact ⟨B i i, by ring⟩
  · have h' : (Ψ * Y)ᵀ * g3I7 * (Ψ * Y * m.adjugate) =
      m.det • 1 + (4 : ℤ) • ((B + Bᵀ) * m.adjugate) := by
      rw [← Matrix.mul_assoc, hG, Matrix.add_mul, mul_adjugate, Matrix.smul_mul]
    rw [h', Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      show ∀ a b c : ℤ, a * c + b - c = (a - 1) * c + b from fun _ _ _ => by ring]
    exact dvd_add (dvd_mul_of_dvd_left hodd _) (dvd_mul_of_dvd_left (by norm_num) _)

/-- The covector `s ≢ 0 (mod 2)` orthogonal to the columns of `A` has `s·r` odd if `det m` is odd.
-/
theorem two_dot (A : Matrix (Fin 7) (Fin 6) ℤ)
    (hdet : ¬ 2 ∣ (Aᵀ * Classification.Sufficiency7.G7 * A).det) {v : Fin 7 → ZMod 2}
    (hv0 : v ≠ 0) (hv : ∀ j, ∑ a, v a * (A a j : ZMod 2) = 0) :
    v ⬝ᵥ (fun i => (r7 i : ZMod 2)) ≠ 0 := by
  intro h0
  set A2 := A.map (Int.castRingHom (ZMod 2))
  set B : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
    Matrix.of fun a j => Fin.lastCases ((r7 a : ℤ) : ZMod 2) (fun j' => A2 a j') j
  have hB : v ᵥ* B = 0 := by
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have h0' := h0
      simp only [dotProduct] at h0'
      simpa only [B, vecMul, dotProduct, of_apply, Fin.lastCases_last, Pi.zero_apply] using h0'
    · simpa [B, vecMul, dotProduct, A2] using hv j'
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv0, hB⟩)
  set w' : Fin 6 → ZMod 2 := fun j => w (Fin.castSucc j)
  have hsplit : A2 *ᵥ w' + w (Fin.last 6) • (fun i => (r7 i : ZMod 2)) = B *ᵥ w := by
    funext a
    simp only [B, mulVec, dotProduct, Fin.sum_univ_castSucc, of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w']
    ring
  rw [hw] at hsplit
  have hGr : (Classification.Sufficiency7.G7.map (Int.castRingHom (ZMod 2))) *ᵥ
      (fun i => (r7 i : ZMod 2)) = 0 := by
    rw [castN_mulVec]
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast G7_r7 i)
  have hAw : A2 *ᵥ w' = -(w (Fin.last 6) • fun i => (r7 i : ZMod 2)) :=
      eq_neg_of_add_eq_zero_left hsplit
  have hm : (A2ᵀ * Classification.Sufficiency7.G7.map (Int.castRingHom (ZMod 2)) *
      A2) *ᵥ w' = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hAw, mulVec_neg, mulVec_smul, hGr, smul_zero, neg_zero,
      mulVec_zero]
  have hdet2 : (A2ᵀ * Classification.Sufficiency7.G7.map (Int.castRingHom (ZMod 2)) *
      A2).det ≠ 0 := by
    rw [← map_gram, det_map_cast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdet
  have hw'0 : w' = 0 := by
    by_contra hne
    exact hdet2 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w', hne, hm⟩)
  rw [hw'0, mulVec_zero, zero_add] at hsplit
  have hl : w (Fin.last 6) = 0 := by
    have := congrFun hsplit 1
    simpa [r7] using this
  apply hw0
  funext j
  refine Fin.lastCases hl (fun j' => ?_) j
  exact congrFun hw'0 j'

/-- `E₆ ⊥ I₂`, as an explicit matrix. -/
def gE6I2m : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0,
    0, 0, 0, 0, 1]

/-- `E₆ ⊥ ⟨6⟩`, as an explicit matrix. -/
def K61m : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0; 0, -1, -1, 2, -1, 0, 0;
    0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, -1, 2, 0; 0, 0, 0, 0, 0, 0, 6]

theorem gE6I2_eq : gE6I2 = gE6I2m := by decide +kernel

theorem K61_eq' : K61 = K61m := by decide +kernel

theorem K61m_det : K61m.det = 18 := by rw [K61m]; eval_det

/-- `E₆ ⊥ ⟨6⟩ → E₆ ⊥ I₂` modulo `p`, with `a² + b² = 6`. -/
def J61 {p : ℕ} (a b : ZMod p) : Matrix (Fin 8) (Fin 7) (ZMod p) :=
  !![1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, a; 0, 0, 0, 0, 0, 0, b]

/-- **`E₆ ⊥ I₂` represents `E₆ ⊥ ⟨6⟩` over `ℤ_p`, `p ≥ 5`.** -/
theorem locallyRepresents_gE6I2_K61 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    LocallyRepresents gE6I2 K61 p := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (6 : ZMod p)
  rw [gE6I2_eq, K61_eq']
  refine locallyRepresents_of_seed h2 (by decide) (by decide) (seed_of_det _ _ (J61 a b) ?_ ?_)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J61, gE6I2m, K61m, Matrix.mul_apply, Fin.sum_univ_succ]
    linear_combination hab
  · rw [det_map_cast, K61m_det]
    intro h0
    have hd : ((18 : ℤ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    have hp := (Fact.out : p.Prime)
    have : p ∣ 2 * 3 ^ 2 := by exact_mod_cast hd
    rcases (Nat.Prime.dvd_mul hp).mp this with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))

/-- **`E₆ ⊥ I₂` represents `E₇` over `ℤ_p`, `p ≥ 5`.** -/
theorem locallyRepresents_gE6I2_G7 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    LocallyRepresents gE6I2 Classification.Sufficiency7.G7 p := by
  have : Fact p.Prime := ⟨hp⟩
  refine (locallyRepresents_gE6I2_K61 p h2 h3).trans
      (locallyRepresents_of_scaled adjugateP61 (c := 3) ?_ hp ?_)
  · decide +kernel
  · intro hd
    have : p ∣ 3 := by exact_mod_cast hd
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)

/-! ### The genus case -/

theorem rootE7_gram' : rootE7.gram = Classification.Sufficiency7.G7 := by decide +kernel

/-- `⟨3⟩ ⊥ I₇ ⊂ I₁₀`. -/
def R3 : Matrix (Fin 10) (Fin 8) ℤ :=
  Matrix.of fun r c => if r.val < 3 then (if c.val = 0 then 1 else 0) else
      (if c.val + 2 = r.val then 1 else 0)

theorem R3_gram : R3ᵀ * R3 = g3I7 := by decide +kernel

/-- `E₆ ⊥ I₂ ⊂ E₆ ⊥ I₄`. -/
def RE : Matrix (Fin 6) (Fin 8) ℤ := Matrix.of fun a c => if a.val = c.val then 1 else 0
def RI : Matrix (Fin 4) (Fin 8) ℤ := Matrix.of fun b c => if b.val + 6 = c.val then 1 else 0

theorem RE_RI_gram : REᵀ * G6 * RE + RIᵀ * RI = gE6I2 := by decide +kernel

/-- **The genus case**: `det m` prime to 6, with `E₇_x` anisotropic. -/
theorem nice_of_anisotropic (A : Matrix (Fin 7) (Fin 6) ℤ)
    (h2 : ¬ 2 ∣ (Aᵀ * Classification.Sufficiency7.G7 * A).det)
    (h3 : ¬ 3 ∣ (Aᵀ * Classification.Sufficiency7.G7 * A).det) {s : Fin 7 → ℤ} (hs : Host 3 s P3)
    (hA : ∀ j, 3 ∣ ∑ a, s a * A a j) : Nice (Aᵀ * Classification.Sufficiency7.G7 * A) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet0 : (Aᵀ * Classification.Sufficiency7.G7 * A).det ≠ 0 := fun h => h2 (h ▸ dvd_zero 2)
  set ℓ := rootE7.ofPullback A (rootE7.injective_of_det (by rwa [rootE7_gram']))
  have hℓ : ℓ.gram = Aᵀ * Classification.Sufficiency7.G7 * A := by simp [ℓ, rootE7_gram']
  have hloc : ∀ p : ℕ, p.Prime → LocallyRepresents g3I7 ℓ.gram p := by
    intro p hp
    rw [hℓ]
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨v, hv0, hv⟩ := exists_orthogonal 2 A 1
      have hv' : ∀ j, ∑ a, v a * (A a j : ZMod 2) = 0 := fun j => by simpa using hv j
      refine local2_of_host (two_host (liftZ v) ?_) A (fun j => ?_) h2
      · intro hd
        apply two_dot A h2 hv0 hv'
        rw [← cast_liftZ v]
        have e : ((fun i => (liftZ v i : ZMod 2)) ⬝ᵥ fun i => (r7 i : ZMod 2)) =
            ((liftZ v ⬝ᵥ r7 : ℤ) : ZMod 2) := by simp [dotProduct]
        rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hd
      · have := orthogonal_dvd A 1 (by simp) hv j
        simpa using this
    by_cases hp3 : p = 3
    · subst hp3; exact local3_of_host hs A hA h3
    · exact (locallyRepresents_g3I7_gE6I2 p hp).trans
        ((locallyRepresents_gE6I2_G7 p hp hp2 hp3).trans (locallyRepresents_of_eq A rfl p))
  rcases E6I2.represents_3I7_or_E6I2 ℓ hloc with ⟨X, hX⟩ | ⟨X, hX⟩
  · exact Or.inr
      ⟨10, R3 * X, by rw [← hℓ, ← hX, ← R3_gram]; simp only [transpose_mul, Matrix.mul_assoc]⟩
  · refine Or.inl ⟨RE * X, RI * X, ?_⟩
    rw [← hℓ, ← hX, ← RE_RI_gram]
    simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-! ### The induction -/

/-- **`Aᵀ E₇ A` is represented by `E₆ ⊥ I₄` or is a sum of squares.** -/
theorem nice_m7 (A : Matrix (Fin 7) (Fin 6) ℤ) :
    Nice (Aᵀ * Classification.Sufficiency7.G7 * A) := by
  suffices H : ∀ n (A : Matrix (Fin 7) (Fin 6) ℤ),
      (Aᵀ * Classification.Sufficiency7.G7 * A).det.natAbs = n →
      Nice (Aᵀ * Classification.Sufficiency7.G7 * A) from H _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set m := Aᵀ * Classification.Sufficiency7.G7 * A with hm_def
  by_cases h2 : 2 ∣ m.det
  · exact nice_of_even A h2
  have hdet0 : m.det ≠ 0 := fun h => h2 (h ▸ dvd_zero 2)
  by_cases h3 : 3 ∣ m.det
  · -- a radical vector modulo 3
    obtain ⟨c, k, hk, hc⟩ := exists_kernel 3 m (by exact_mod_cast h3)
    have hc' : ∀ i, (3 : ℤ) ∣ (m *ᵥ c) i := fun i => by exact_mod_cast hc i
    by_cases hx : ∀ i, (3 : ℤ) ∣ (A *ᵥ c) i
    · -- `A c ≡ 0`: divide the `k`-th column by 3
      obtain ⟨U, hU⟩ : ∃ U, U = columnU c k := ⟨_, rfl⟩
      have hUk (a : Fin 6) : U a k = c a := by rw [hU]; exact columnU_column c k a
      obtain ⟨A'', hA''⟩ : ∃ A'' : Matrix (Fin 7) (Fin 6) ℤ,
          A'' = Matrix.of fun a j => if j = k then (A * U) a j / 3 else (A * U) a j := ⟨_, rfl⟩
      obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin 6) (Fin 6) ℤ,
          D = Matrix.diagonal fun j => if j = k then 3 else 1 :=
        ⟨_, rfl⟩
      have hAU : A'' * D = A * U := by
        ext a j
        rw [hA'', hD, mul_diagonal, of_apply]
        by_cases hj : j = k
        · subst hj
          have : (A * U) a j = (A *ᵥ c) a := by
            simp only [Matrix.mul_apply, mulVec, dotProduct, hUk]
          rw [ite_eq_left rfl, ite_eq_left rfl, Int.ediv_mul_cancel (this ▸ hx a)]
        · rw [ite_eq_right hj, ite_eq_right hj, mul_one]
      have hA : A = A'' * (D * U.adjugate) := by
        rw [← Matrix.mul_assoc, hAU, Matrix.mul_assoc, hU, U_adjugate c k hk, Matrix.mul_one]
      have hm'' : m = (D * U.adjugate)ᵀ * (A''ᵀ * Classification.Sufficiency7.G7 * A'') *
          (D * U.adjugate) := by
        rw [hm_def]; conv_lhs => rw [hA]
        simp only [transpose_mul, Matrix.mul_assoc]
      have hdet : m.det = 9 * (A''ᵀ * Classification.Sufficiency7.G7 * A'').det := by
        have e1 : (A * U)ᵀ * Classification.Sufficiency7.G7 * (A * U) = Uᵀ * m * U := by
          simp only [hm_def, transpose_mul, Matrix.mul_assoc]
        have hDt : Dᵀ = D := by rw [hD, diagonal_transpose]
        have e2 : (A * U)ᵀ * Classification.Sufficiency7.G7 * (A * U) =
            D * (A''ᵀ * Classification.Sufficiency7.G7 * A'') * D := by
          rw [← hAU, transpose_mul, hDt]; simp only [Matrix.mul_assoc]
        have hD3 : D.det = 3 := by
          rw [hD, det_diagonal, Finset.prod_eq_single k (fun j _ hj => ite_eq_right hj) (by simp),
              ite_eq_left rfl]
        have hdU : U.det = 1 := by rw [hU]; exact det_U c k hk
        have := congrArg det (e1.symm.trans e2)
        rw [det_mul, det_mul, det_mul, det_mul, det_transpose, hdU, hD3] at this
        linear_combination this
      have hlt : (A''ᵀ * Classification.Sufficiency7.G7 * A'').det.natAbs < n := by
        rw [← hn, hdet, Int.natAbs_mul]
        have : (A''ᵀ * Classification.Sufficiency7.G7 * A'').det ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hdet; exact hdet0 hdet
        have := Int.natAbs_pos.mpr this
        rw [show (9 : ℤ).natAbs = 9 from rfl]
        omega
      rw [hm'']
      exact (ih _ hlt A'' rfl).conj _
    · -- `x = A c ≢ 0` is isotropic
      have hq : 3 ∣ (A *ᵥ c) ⬝ᵥ (Classification.Sufficiency7.G7 *ᵥ (A *ᵥ c)) := by
        have e : (A *ᵥ c) ⬝ᵥ (Classification.Sufficiency7.G7 *ᵥ (A *ᵥ c)) = c ⬝ᵥ (m *ᵥ c) := by
          simp only [hm_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        rw [e]
        exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hc' i) _
      refine nice_of_PE (isotropic_host _ hx hq) A fun j => ?_
      have e : ∑ a, (Classification.Sufficiency7.G7 *ᵥ (A *ᵥ c)) a * A a j = (m *ᵥ c) j := by
        rw [hm_def, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [mulVec, dotProduct, transpose_apply]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [e]; exact hc' j
  · -- `det m` prime to 6
    obtain ⟨v, hv0, hv⟩ := exists_orthogonal 3 A Classification.Sufficiency7.G7
    have hA := orthogonal_dvd A Classification.Sufficiency7.G7 G7_transpose hv
    have hx : ¬ ∀ i, (3 : ℤ) ∣ liftZ v i := by
      intro h
      apply hv0
      rw [← cast_liftZ v]
      funext i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by exact_mod_cast h i)
    by_cases hq : 3 ∣ liftZ v ⬝ᵥ (Classification.Sufficiency7.G7 *ᵥ liftZ v)
    · exact nice_of_PE (isotropic_host _ hx hq) A fun j => by exact_mod_cast hA j
    · exact nice_of_anisotropic A h2 h3 (anisotropic_host _ hq) fun j => by exact_mod_cast hA j

/-! ### `E₆ ⊥ I₇` -/

/-- **`E₆ ⊥ I₇` is 6-universal** (Oh, Theorem 2.5). -/
theorem isUniversal_E6I7 : (orthogonalSumFin rootE6 (standardLattice 7)).IsUniversal 6 := by
  refine isUniversal_of_rank _ 6 fun S => ?_
  rcases I8A1.represents_I8A1_or_E7I2 S (fun p hp => I8A1.represents6 S.gram S.gram_isSymm.eq
      S.gram_det_pos.ne' p hp) with
    ⟨X, hX⟩ | ⟨X, hX⟩
  · exact sumOfSquares_E6I7 S (double X) (by rw [double_gram, hX])
  · rw [K9_apply] at hX
    rcases nice_m7 (Classification.Sufficiency7.EA9 * X) with ⟨C, D, hCD⟩ | ⟨N, W, hW⟩
    · refine represents_E6I7 S C (Classification.Sufficiency8.stack D
        (Classification.Sufficiency8.stack (Classification.Sufficiency7.EB9 * X)
        (0 : Matrix (Fin 1) (Fin 6) ℤ))) ?_
      rw [Classification.Sufficiency8.stack_gram, Classification.Sufficiency8.stack_gram, ← hX,
          ← hCD, transpose_zero, Matrix.zero_mul, add_zero, add_assoc]
    · exact sumOfSquares_E6I7 S (Classification.Sufficiency8.stack W
        (Classification.Sufficiency7.EB9 * X))
        (by rw [Classification.Sufficiency8.stack_gram, hW, hX])

end KimKimOh.Classification.Sufficiency6
