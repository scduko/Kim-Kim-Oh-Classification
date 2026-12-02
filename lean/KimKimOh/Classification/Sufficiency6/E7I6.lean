import KimKimOh.Classification.Sufficiency6.Code
import KimKimOh.Classification.Sufficiency7.E7I8
import KimKimOh.Genus.I8A1.Genus
import KimKimOh.Genus.I8A1.Local
import KimKimOh.Genus.E7A1.ClassOne

/-!
# `E₇ ⊥ I₆` is 6-universal (Oh, Theorem 2.3)

A lattice `ℓ` of rank 6 is represented by `I₈ ⊥ A₁` over every `ℤ_p` (`I8A1.represents6`), hence by
`I₈ ⊥ A₁` or by `E₇ ⊥ I₂`, the two classes of the genus (`I8A1.represents_I8A1_or_E7I2`). The second
case is immediate. In the first, `ℓ = X'ᵀ X' + 2 yᵀ y` with `X'` the `I₈` part and `y` the `A₁`
part.

* If the annihilator of the columns of `X'` modulo 2 has a word of weight `2 ≤ s ≤ 6` (`code8`),
  write `A₁ ⊂ I₂` as `y ↦ (y, y)` (`double`): `ℓ ⊆ I₁₀` has a set of 4 to 6 coordinates of even sum
  (the word, with the two new coordinates if `s ≤ 4`), so `ℓ ⊆ D_t ⊥ I_{10−t}` with
  `D_t ⊆ D₆ ⊂ E₇` (`Classification.Sufficiency7.P7`; `represents_I10_weight`).
* Otherwise the annihilator contains `eᵢ` and `𝟙`, and no other word vanishes at `i` and at a second
  coordinate (`code8`): the row `i` of `X'` is even and the other rows `Y` have even column sums, so
  `ℓ ⊆ ⟨4⟩ ⊥ D₇ ⊥ A₁`. The lattice `Yᵀ Y` is represented by `E₇ ⊥ A₁` (class number one,
  `E7A1.localGlobal`; `represents_hard`). At an odd prime, `E₇ ⊥ A₁` contains a frame of norm 4
  (`M7`), so it represents `I₇` over `ℤ_p` (`localOdd`). At 2, six rows `W` of `Y` have odd
  determinant (the annihilator), and `Yᵀ Y ≡ Wᵀ A₆ W` modulo 2, and modulo 4 on the diagonal, with
  `A₆ ⊂ E₇` (`PA6`); Hensel's lemma applies since `E₇ ⊥ A₁` is even (`local2`). Then
  `ℓ → E₇ ⊥ A₁ ⊥ ⟨4⟩ ⊥ A₁ → E₇ ⊥ I₅`.
-/

open Matrix QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.Lattices QuadFormsKB.LocalDensity

namespace KimKimOh.Classification.Sufficiency6

open GramLattice EvenCoords Classification.Sufficiency8 Classification.Sufficiency7 Local I8A1 E7A1

/-! ### `E₇ ⊥ I₆` -/

/-- The `E₇` coordinates of `E₇ ⊥ I₆`. -/
def RA : Matrix (Fin 7) (Fin 13) ℤ :=
  Matrix.of fun (a : Fin 7) (r : Fin 13) => if r.val = a.val then 1 else 0

/-- The `I₆` coordinates of `E₇ ⊥ I₆`. -/
def RB : Matrix (Fin 6) (Fin 13) ℤ :=
  Matrix.of fun (a : Fin 6) (r : Fin 13) => if r.val = a.val + 7 then 1 else 0

theorem gramE7I6_split : (orthogonalSumFin rootE7 (standardLattice 6)).gram =
    RAᵀ * G7 * RA + RBᵀ * RB := by
  decide +kernel

theorem RA_RA : RA * RAᵀ = 1 := by decide +kernel
theorem RA_RB : RA * RBᵀ = 0 := by decide +kernel
theorem RB_RA : RB * RAᵀ = 0 := by decide +kernel
theorem RB_RB : RB * RBᵀ = 1 := by decide +kernel

/-- `E₇ ⊥ I₆` represents `Aᵀ G₇ A + Bᵀ B`. -/
theorem represents_E7I6 (S : GramLattice (Fin 6)) (A : Matrix (Fin 7) (Fin 6) ℤ)
    (B : Matrix (Fin 6) (Fin 6) ℤ)
    (h : Aᵀ * G7 * A + Bᵀ * B = S.gram) :
    (orthogonalSumFin rootE7 (standardLattice 6)).Represents S := by
  set X := RAᵀ * A + RBᵀ * B
  have hA : RA * X = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, RA_RA, RA_RB, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  have hB : RB * X = B := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, RB_RA, RB_RB, Matrix.one_mul,
      Matrix.zero_mul, zero_add]
  refine ⟨X, ?_⟩
  rw [gramE7I6_split, ← h, ← hA, ← hB]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]

/-- `Pᵀ P + Qᵀ Q` as `Bᵀ B` with six rows. -/
theorem exists_I6 {a b n : ℕ} (P : Matrix (Fin a) (Fin n) ℤ) (Q : Matrix (Fin b) (Fin n) ℤ)
    (h : a + b ≤ 6) :
    ∃ B : Matrix (Fin 6) (Fin n) ℤ, Bᵀ * B = Pᵀ * P + Qᵀ * Q :=
  ⟨compress 6 (stack P Q) Finset.univ, by
    rw [compress_gram _ _ (by simpa using h) (by simp), stack_gram]⟩

/-! ### Sublattices of `I₁₀` -/

/-- **Sublattices of `I₁₀`** with a word of weight 4 to 6 in the annihilator are represented by
`E₇ ⊥ I₆`. -/
theorem represents_I10_weight {n : ℕ} (X : Matrix (Fin 10) (Fin n) ℤ) {v : Fin 10 → ZMod 2}
    (hv : v ∈ annihilator X)
    (h4 : 4 ≤ weight v) (h6 : weight v ≤ 6) :
    ∃ (A : Matrix (Fin 7) (Fin n) ℤ) (B : Matrix (Fin 6) (Fin n) ℤ),
        Aᵀ * G7 * A + Bᵀ * B = Xᵀ * X := by
  refine represents_of_even_rows_general G7 P7 P7_gram P7_row X
    (Finset.univ.filter fun i => v i ≠ 0) h6 ?_
    fun k => by simpa [Finset.sum_filter] using even_support_sum hv k
  rw [Finset.card_compl, Fintype.card_fin]
  unfold weight at h4
  omega

/-- The `I₈` part of `I₈ ⊥ A₁`. -/
def top8 {n : ℕ} (X : Matrix (Fin 9) (Fin n) ℤ) : Matrix (Fin 8) (Fin n) ℤ :=
  Matrix.of fun a j => X a.castSucc j

/-- `I₈ ⊥ A₁ ⊂ I₁₀`: the last row twice. -/
def double {n : ℕ} (X : Matrix (Fin 9) (Fin n) ℤ) : Matrix (Fin 10) (Fin n) ℤ :=
  Matrix.of fun r j => if h : r.val < 9 then X ⟨r.val, h⟩ j else X 8 j

theorem double_castSucc {n : ℕ} (X : Matrix (Fin 9) (Fin n) ℤ) (a : Fin 9) (j : Fin n) :
    double X a.castSucc j = X a j := by
  simp [double, a.isLt]

theorem double_last {n : ℕ} (X : Matrix (Fin 9) (Fin n) ℤ) (j : Fin n) :
    double X (Fin.last 9) j = X 8 j := by
  simp [double]

theorem gI8A1_apply {n : ℕ} (X : Matrix (Fin 9) (Fin n) ℤ) (j k : Fin n) :
    (Xᵀ * gI8A1 * X) j k = ∑ a, top8 X a j * top8 X a k + 2 * (X 8 j * X 8 k) := by
  rw [gI8A1_eq_dA, Pieces.dA, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.mul_diagonal, transpose_apply, Pieces.wA, Fin.val_castSucc, Fin.val_last, top8,
    of_apply]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by simp [a.isLt.ne]
  · simp only [↓reduceIte]; rw [show Fin.last 8 = 8 from rfl]; ring

theorem double_gram {n : ℕ} (X : Matrix (Fin 9) (Fin n) ℤ) : (double X)ᵀ * double X =
    Xᵀ * gI8A1 * X := by
  ext j k
  rw [gI8A1_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [transpose_apply, double_castSucc, double_last, top8, of_apply]
  rw [show Fin.last 8 = 8 from rfl]
  ring

/-- **The first case**: a word of weight 2 to 6 for the `I₈` part. -/
theorem represents_easy {n : ℕ} (X : Matrix (Fin 9) (Fin n) ℤ) {v : Fin 8 → ZMod 2}
    (hv : v ∈ annihilator (top8 X))
    (h2 : 2 ≤ weight v) (h6 : weight v ≤ 6) :
    ∃ (A : Matrix (Fin 7) (Fin n) ℤ) (B : Matrix (Fin 6) (Fin n) ℤ),
      Aᵀ * G7 * A + Bᵀ * B = Xᵀ * gI8A1 * X := by
  classical
  set c : ZMod 2 := if weight v ≤ 4 then 1 else 0 with hc
  set v' : Fin 10 → ZMod 2 := fun r => if h : r.val < 8 then v ⟨r.val, h⟩ else c with hv'def
  have e1 : ∀ b : Fin 8, v' b.castSucc.castSucc = v b := fun b => by simp [v', b.isLt]
  have e2 : v' (Fin.last 8).castSucc = c := by simp [v']
  have e3 : v' (Fin.last 9) = c := by simp [v']
  have hv' : v' ∈ annihilator (double X) := by
    rw [mem_annihilator] at hv ⊢
    intro j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [e1, e2, e3, double_castSucc, double_last]
    have := hv j
    simp only [top8, of_apply] at this
    rw [this, zero_add, show Fin.last 8 = 8 from rfl, ← add_mul,
      show c + c = 0 by rcases zmod2_cases c with h | h <;> rw [h] <;> decide, zero_mul]
  have hw : weight v' = weight v + 2 * (if c ≠ 0 then 1 else 0) := by
    rw [weight_eq_sum, weight_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [e1, e2, e3]
    ring
  have hc' : (if c ≠ 0 then 1 else 0) = if weight v ≤ 4 then 1 else 0 := by
    by_cases h : weight v ≤ 4 <;> simp [c, h]
  rw [hc'] at hw
  obtain ⟨A, B, h⟩ :=
      represents_I10_weight (double X) hv' (by split_ifs at hw <;> omega)
      (by split_ifs at hw <;> omega)
  exact ⟨A, B, by rw [h, double_gram]⟩

/-! ### The second case: `D₇` and the class number one of `E₇ ⊥ A₁` -/

/-- A frame of norm 4 in `E₇ ⊥ A₁`: the columns of `P7` (`D₆ ⊂ E₇`) and `r + e₈`, with `r = −α₃` a
root of `E₇` orthogonal to `D₆`. -/
def M7 : Matrix (Fin 8) (Fin 7) ℤ :=
  !![-2, -2, 0, 0, 0, 0, 0; -3, -1, -1, -1, -1, -1, 0; -3, -3, -1, -1, -1, -1, -1;
    -4, -4, -2, -2, -2, -2, 0; -3, -3, -3, -1, -1, -1, 0; -2, -2, -2, -2, 0, 0, 0;
    -1, -1, -1, -1, -1, 1, 0; 0, 0, 0, 0, 0, 0, 1]

theorem M7_gram : M7ᵀ * gE7A1 * M7 = (4 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by decide +kernel

/-- **Odd primes**: `E₇ ⊥ A₁` represents `I₇`, hence every `Yᵀ Y`, over `ℤ_p`. -/
theorem localOdd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (Y : Matrix (Fin 7) (Fin 6) ℤ) :
    LocallyRepresents gE7A1 (Yᵀ * Y) p := by
  have h1 : LocallyRepresents gE7A1 ((4 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) p :=
    locallyRepresents_of_eq M7 M7_gram p
  have h2 : LocallyRepresents ((4 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ))
      (1 : Matrix (Fin 7) (Fin 7) ℤ) p := by
    refine LocalRank3.locallyRepresents_conj hp ((2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) ?_ ?_
    · rw [transpose_smul, transpose_one, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      norm_num
    · rw [det_smul, det_one, mul_one, Fintype.card_fin]
      intro h
      have h' : (p : ℤ) ∣ ((2 ^ 7 : ℕ) : ℤ) := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')))
  exact h1.trans (h2.trans (locallyRepresents_of_eq Y (by rw [Matrix.mul_one]) p))

/-- The Gram matrix of `A₆` in the basis `eⱼ − e₇`. -/
def JA6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun j k => if j = k then 2 else 1

theorem JA6_eq : JA6 = (1 : Matrix (Fin 6) (Fin 6) ℤ) + Matrix.of fun _ _ => 1 := by decide

theorem JA6_sq : JA6 * JA6 = (1 : Matrix (Fin 6) (Fin 6) ℤ) + (2 : ℤ) • Matrix.of fun _ _ => 4 := by
  decide

/-- `A₆ ⊂ E₇ ⊥ A₁`: the sums `αⱼ + ⋯ + α₇` of the simple roots of the chain `α₁, α₃, …, α₇`. -/
def PA6 : Matrix (Fin 8) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 1, 1, 1, 0, 0, 0; 1, 1, 1, 1, 0, 0;
    1, 1, 1, 1, 1, 0; 1, 1, 1, 1, 1, 1; 0, 0, 0, 0, 0, 0]

theorem PA6_gram : PA6ᵀ * gE7A1 * PA6 = JA6 := by decide +kernel

theorem PA6_conj (W M : Matrix (Fin 6) (Fin 6) ℤ) :
    (PA6 * W)ᵀ * gE7A1 * (PA6 * M) = Wᵀ * JA6 * M := by
  rw [← PA6_gram]; simp only [transpose_mul, Matrix.mul_assoc]

theorem JA6_conj_apply (W : Matrix (Fin 6) (Fin 6) ℤ) (j k : Fin 6) :
    (Wᵀ * JA6 * W) j k = (Wᵀ * W) j k + (∑ a, W a j) * ∑ a, W a k := by
  rw [JA6_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, transpose_apply, of_apply, mul_one, Finset.sum_mul, Finset.mul_sum]

/-- **The prime 2**: if `W` has odd determinant and the rows of `W` and `r` have even column sums,
then `E₇ ⊥ A₁` represents `Wᵀ W + rᵀ r` over `ℤ₂` (Hensel's lemma from `Wᵀ A₆ W`). -/
theorem local2 (W : Matrix (Fin 6) (Fin 6) ℤ) (r : Fin 6 → ℤ) (hW : ¬ (2 : ℤ) ∣ W.det)
    (hr : ∀ j, (2 : ℤ) ∣ ∑ a, W a j + r j) (S : Matrix (Fin 6) (Fin 6) ℤ)
    (hS : ∀ j k, S j k = (Wᵀ * W) j k + r j * r k) : LocallyRepresents gE7A1 S 2 := by
  have hSt : Sᵀ = S := by
    ext j k
    rw [transpose_apply, hS, hS, mul_comm (r k), ← transpose_apply (Wᵀ * W), transpose_mul,
      transpose_transpose]
  set s : Fin 6 → ℤ := fun j => ∑ a, W a j
  have key : ∀ j k, ((PA6 * W)ᵀ * gE7A1 * (PA6 * W)) j k - S j k = s j * s k - r j * r k := by
    intro j k
    rw [PA6_conj, JA6_conj_apply, hS]
    ring
  refine fun k => hensel gE7A1 (by decide) S hSt 2 (by norm_num) 1 le_rfl (PA6 * W)
    (PA6 * (JA6 * adjugate Wᵀ)) (fun v => ?_) (fun j l => ?_) (fun j => ?_) (fun j l => ?_) k
  · rw [pow_zero, one_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact K71_even _
  · rw [key, pow_one]
    obtain ⟨t, ht⟩ := hr j
    obtain ⟨u, hu⟩ := hr l
    exact ⟨s j * u - r l * t, by linear_combination s j * hu - r l * ht⟩
  · rw [key, pow_one]
    obtain ⟨t, ht⟩ := hr j
    exact ⟨t * (t - r j), by linear_combination (s j - r j + 2 * t) * ht⟩
  · rw [PA6_conj, ← Matrix.mul_assoc, Matrix.mul_assoc Wᵀ, JA6_sq, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, mul_adjugate, det_transpose, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ W.det - 1 := by
      rcases Int.even_or_odd W.det with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact absurd ⟨a, by rw [ha]; ring⟩ hW
      · exact ⟨a, by rw [ha]; ring⟩
    refine ⟨t * (1 : Matrix (Fin 6) (Fin 6) ℤ) j l +
      (Wᵀ * (Matrix.of fun _ _ => (4 : ℤ)) * adjugate Wᵀ : Matrix (Fin 6) (Fin 6) ℤ) j l, ?_⟩
    linear_combination (1 : Matrix (Fin 6) (Fin 6) ℤ) j l * ht

theorem gram_standardLattice7 : (standardLattice 7).gram = 1 := by
  ext i j; simp [standardLattice, diagonalLattice, Matrix.one_apply]

/-- **The second case**: the row `i` of `X'` is even, the column sums are even, and no word of the
annihilator other than `0` vanishes at `i` and at a second coordinate. Then the other rows `Y` have
`Yᵀ Y = Hᵀ (E₇ ⊥ A₁) H`. -/
theorem represents_hard (X' : Matrix (Fin 8) (Fin 6) ℤ) (i : Fin 8)
    (hi : Pi.single i 1 ∈ annihilator X')
    (h1 : (fun _ => 1) ∈ annihilator X')
    (hU : ∀ j ≠ i, ∀ v ∈ annihilator X', v i = 0 → v j = 0 → v = 0) :
    ∃ H : Matrix (Fin 8) (Fin 6) ℤ, ∀ j k,
        (X'ᵀ * X') j k = (Hᵀ * gE7A1 * H) j k + X' i j * X' i k := by
  classical
  set Y : Matrix (Fin 7) (Fin 6) ℤ := Matrix.of fun a j => X' (i.succAbove a) j with hYdef
  set W : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun a j => X' (i.succAbove a.castSucc) j with hWdef
  set r : Fin 6 → ℤ := fun j => X' (i.succAbove (Fin.last 6)) j with hrdef
  have hsplit : ∀ j k, (X'ᵀ * X') j k = (Yᵀ * Y) j k + X' i j * X' i k := by
    intro j k
    simp only [Matrix.mul_apply, transpose_apply, Y, of_apply]
    rw [Fin.sum_univ_succAbove _ i]
    ring
  have hYY : ∀ j k, (Yᵀ * Y) j k = (Wᵀ * W) j k + r j * r k := by
    intro j k
    simp only [Matrix.mul_apply, transpose_apply, Y, W, r, of_apply]
    rw [Fin.sum_univ_castSucc]
  have hrow : ∀ j, ((X' i j : ℤ) : ZMod 2) = 0 := by
    intro j
    simpa [Pi.single_apply] using (mem_annihilator.mp hi) j
  have hcol : ∀ j, (2 : ℤ) ∣ ∑ a, W a j + r j := by
    intro j
    have e : ∑ a, W a j + r j = ∑ a, X' (i.succAbove a) j :=
      (Fin.sum_univ_castSucc (fun a => X' (i.succAbove a) j)).symm
    have := (mem_annihilator.mp h1) j
    rw [Fin.sum_univ_succAbove _ i, one_mul, hrow j, zero_add] at this
    rw [e]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    push_cast
    simpa using this
  have hW : ¬ (2 : ℤ) ∣ W.det := by
    intro hd
    have h0 : (W.map (Int.castRingHom (ZMod 2))).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    set v : Fin 8 → ZMod 2 :=
      Fin.insertNth (α := fun _ => ZMod 2) i 0 (Fin.snoc (α := fun _ => ZMod 2) u 0) with hvdef
    have hv : v ∈ annihilator X' := by
      rw [mem_annihilator]
      intro j
      rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_castSucc]
      simp only [v, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.snoc_castSucc,
        Fin.snoc_last, zero_mul, zero_add, add_zero]
      simpa [Matrix.vecMul, dotProduct, W] using congrFun hu j
    have hvi : v i = 0 := by simp only [v, Fin.insertNth_apply_same]
    have hvj : v (i.succAbove (Fin.last 6)) = 0 := by
      simp only [v, Fin.insertNth_apply_succAbove, Fin.snoc_last]
    have h0v := hU (i.succAbove (Fin.last 6)) (Fin.succAbove_ne i _) v hv hvi hvj
    apply hu0
    funext a
    have := congrFun h0v (i.succAbove a.castSucc)
    simpa only [v, Fin.insertNth_apply_succAbove, Fin.snoc_castSucc, Pi.zero_apply] using this
  have hWdet : W.det ≠ 0 := fun h => hW (h ▸ dvd_zero 2)
  have hYinj : ∀ x : Fin 6 → ℤ, Y *ᵥ x = 0 → x = 0 := by
    intro x hx
    by_contra hx0
    apply hWdet
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨x, hx0,
        funext fun a => by simpa [Matrix.mulVec, dotProduct, W, Y] using congrFun hx a.castSucc⟩
  let T0 : GramLattice (Fin 6) :=
    ⟨Yᵀ * (standardLattice 7).gram * Y, posDef_pullback_int (standardLattice 7) hYinj⟩
  have hT0 : T0.gram = Yᵀ * Y := by
    show Yᵀ * (standardLattice 7).gram * Y = _
    rw [gram_standardLattice7, Matrix.mul_one]
  obtain ⟨H, hH⟩ := localGlobal T0 fun p hp => by
    rw [hT0]
    by_cases h2 : p = 2
    · subst h2
      exact local2 W r hW hcol (Yᵀ * Y) hYY
    · exact localOdd hp h2 Y
  exact ⟨H, fun j k => by rw [hsplit, hH, hT0]⟩

/-! ### `E₇ ⊥ I₆` -/

theorem gE7A1_apply (H : Matrix (Fin 8) (Fin 6) ℤ) (j k : Fin 6) :
    (Hᵀ * gE7A1 * H) j k =
      ((Matrix.of fun (a : Fin 7) l => H a.castSucc l)ᵀ * G7 *
        (Matrix.of fun (a : Fin 7) l => H a.castSucc l)) j k + 2 * (H 7 j * H 7 k) := by
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, gE7A1, G7]
  simp
  ring

theorem K9_apply (X : Matrix (Fin 9) (Fin 6) ℤ) :
    Xᵀ * ConwaySloane.Mass.sumI G7 2 * X =
    (EA9 * X)ᵀ * G7 * (EA9 * X) + (EB9 * X)ᵀ * (EB9 * X) := by
  rw [sumI_G7, ← K9_split]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]

/-- **`E₇ ⊥ I₆` is 6-universal** (Oh, Theorem 2.3). -/
theorem isUniversal_E7I6 : (orthogonalSumFin rootE7 (standardLattice 6)).IsUniversal 6 := by
  refine isUniversal_of_rank _ 6 fun S => ?_
  rcases represents_I8A1_or_E7I2 S (fun p hp => represents6 S.gram S.gram_isSymm.eq
      S.gram_det_pos.ne' p hp) with
    ⟨X, hX⟩ | ⟨X, hX⟩
  · rcases code8 (top8 X) with ⟨v, hv, h2, h6⟩ | ⟨i, hi, h1, hU⟩
    · obtain ⟨A, B, h⟩ := represents_easy X hv h2 h6
      exact represents_E7I6 S A B (h.trans hX)
    · obtain ⟨H, hH⟩ := represents_hard (top8 X) i hi h1 hU
      refine represents_E7I6 S (Matrix.of fun (a : Fin 7) l => H a.castSucc l)
        (Matrix.of ![H 7, H 7, top8 X i, X 8, X 8, 0]) ?_
      rw [← hX]
      ext j k
      have e := hH j k
      rw [gE7A1_apply] at e
      have e' : ∑ a, top8 X a j * top8 X a k = ((top8 X)ᵀ * top8 X) j k := by
        simp only [Matrix.mul_apply, transpose_apply]
      have hB : ((Matrix.of ![H 7, H 7, top8 X i, X 8, X 8, 0])ᵀ *
          Matrix.of ![H 7, H 7, top8 X i, X 8, X 8, 0]) j k =
          2 * (H 7 j * H 7 k) + top8 X i j * top8 X i k + 2 * (X 8 j * X 8 k) := by
        simp [Matrix.mul_apply, Fin.sum_univ_succ]
        ring
      rw [gI8A1_apply, Matrix.add_apply, e', e, hB]
      ring
  · obtain ⟨B, hB⟩ := exists_I6 (EB9 * X) (0 : Matrix (Fin 0) (Fin 6) ℤ) (by norm_num)
    refine represents_E7I6 S (EA9 * X) B ?_
    rw [hB, ← hX, K9_apply, transpose_zero, Matrix.zero_mul, add_zero]

end KimKimOh.Classification.Sufficiency6
