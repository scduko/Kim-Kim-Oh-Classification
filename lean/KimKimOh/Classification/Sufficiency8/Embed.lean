import KimKimOh.Classification.Sufficiency8.Code
import KimKimOh.Genus.KimOh9D8

/-!
# `D_s ⊥ I_{11−s}` is represented by `E₈ ⊥ I₈`

Step 2 of the argument for sublattices of `I₁₁` of rank 8 (`docs/CLASSIFICATION.md`, section
*Oh's Theorem 3.1 and the case `⟨9⟩ ⊥ I₈`*). The matrix `P8 = 4 W⁻¹` (`W` the basis of `E₈` in
standard coordinates, scaled by 2) satisfies `P8ᵀ G P8 = 4` and has rows constant modulo 2
(`P8_gram`, `P8_row`), so `x ↦ P8 x / 2` maps `D₈ = {x ∈ ℤ⁸ : ∑ xᵢ even}` isometrically into
`E₈` in the coordinates of QuadFormsKB's `e8Data`. If the rows of `X : ℤ^{11×8}` on a word `v` of
the annihilator modulo 2 of weight at most 8 are moved to `E₈` this way, and the other rows (at
most 8) to `I₈`, the result represents `Xᵀ X` (`represents_of_weight_le8`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency8

open EvenCoords KimOh9

/-- `4 W⁻¹`: `x ↦ P8 x / 2` maps `D₈` into `E₈`. -/
def P8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 4; 1, 1, 1, 1, 1, 1, 1, 5; -1, 1, 1, 1, 1, 1, 1, 7;
    0, 0, 2, 2, 2, 2, 2, 10;
    0, 0, 0, 2, 2, 2, 2, 8; 0, 0, 0, 0, 2, 2, 2, 6; 0, 0, 0, 0, 0, 2, 2, 4; 0, 0, 0, 0, 0, 0, 2, 2]

theorem P8_gram : P8ᵀ * G * P8 = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide +kernel

theorem P8_row : ∀ a b : Fin 8, 2 ∣ P8 a b - P8 a 0 := by decide

/-- **Halves.** If `Pᵀ K P = 4` and the rows of `P` are constant modulo 2, then `x ↦ P x / 2` maps
`D_{k+1} = {x : ∑ xᵢ even}` isometrically into `K`: columns of even coordinate sum are represented
by `K`. -/
theorem represents_of_halves {r k n : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (P : Matrix (Fin r) (Fin (k + 1)) ℤ)
    (hP : Pᵀ * K * P = (4 : ℤ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ))
    (hrow : ∀ a b, 2 ∣ P a b - P a 0) (C : Matrix (Fin (k + 1)) (Fin n) ℤ)
        (h : ∀ j, 2 ∣ ∑ a, C a j) :
    ∃ Y : Matrix (Fin r) (Fin n) ℤ, Yᵀ * K * Y = Cᵀ * C := by
  have hdiv : ∀ a j, 2 ∣ ∑ b, P a b * C b j := by
    intro a j
    have e : ∑ b, P a b * C b j = P a 0 * ∑ b, C b j + ∑ b, (P a b - P a 0) * C b j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (h j) _)
      (Finset.dvd_sum fun b _ => dvd_mul_of_dvd_left (hrow a b) _)
  set Y : Matrix (Fin r) (Fin n) ℤ := Matrix.of fun a j => (∑ b, P a b * C b j) / 2 with hYdef
  have hY : (2 : ℤ) • Y = P * C := by
    ext a j; rw [Matrix.mul_apply]; simp [hYdef, Int.mul_ediv_cancel' (hdiv a j)]
  refine ⟨Y, smul_right_injective _ (by norm_num : (4 : ℤ) ≠ 0) ?_⟩
  calc (4 : ℤ) • (Yᵀ * K * Y) = ((2 : ℤ) • Y)ᵀ * K * ((2 : ℤ) • Y) := by
        rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    _ = Cᵀ * (Pᵀ * K * P) * C := by rw [hY, transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (4 : ℤ) • (Cᵀ * C) := by rw [hP, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Sums over the rows of the compressed matrix. -/
theorem sum_compress {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (T : Finset (Fin m))
    (hT : T.card ≤ k)
    (hW : ∀ i ∉ T, ∀ j, W i j = 0) (F : (Fin n → ℤ) → ℤ) (hF : F 0 = 0) :
    ∑ a : Fin k, F (fun j => if h : a.val <
      T.card then W (T.orderEmbOfFin rfl ⟨a.val, h⟩) j else 0) =
      ∑ i, F (W i) := by
  classical
  set e := T.orderEmbOfFin rfl
  set g : ℕ → ℤ := fun a => F (fun j => if h : a < T.card then W (e ⟨a, h⟩) j else 0) with hg
  have hg0 : ∀ a, T.card ≤ a → g a = 0 := by
    intro a ha
    have : (fun j => if h : a < T.card then W (e ⟨a, h⟩) j else 0) = 0 := by
      funext j; simp [show ¬ a < T.card by omega]
    simp only [hg, this, hF]
  have hgb : ∀ b : Fin T.card, g b = F (W (e b)) := by
    intro b; simp only [hg, b.isLt, ↓reduceDIte, Fin.eta]
  calc ∑ a : Fin k, F (fun j => if h : a.val < T.card then W (e ⟨a.val, h⟩) j else 0)
      = ∑ a ∈ Finset.range k, g a := (Fin.sum_univ_eq_sum_range g k)
    _ = ∑ a ∈ Finset.range T.card, g a := by
        refine (Finset.sum_subset (Finset.range_subset_range.mpr hT) fun a _ ha => hg0 a ?_).symm
        simpa using ha
    _ = ∑ b : Fin T.card, F (W (e b)) := by rw [← Fin.sum_univ_eq_sum_range g]; simp only [hgb]
    _ = ∑ i ∈ T, F (W i) := by
        conv_rhs => rw [← Finset.map_orderEmbOfFin_univ T rfl]
        rw [Finset.sum_map]; rfl
    _ = ∑ i, F (W i) := Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by
        rw [show W i = 0 from funext (hW i hi), hF]

/-- The rows of `W` in `T`, moved to the first `T.card` of `k` rows. -/
def compress {m n : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin n) ℤ) (T : Finset (Fin m)) :
    Matrix (Fin k) (Fin n) ℤ :=
  fun a j => if h : a.val < T.card then W (T.orderEmbOfFin rfl ⟨a.val, h⟩) j else 0

/-- **Compressing rows.** A matrix whose nonzero rows lie in a set of at most `k` rows has the
Gram matrix and the column sums of a matrix with `k` rows. -/
theorem compress_gram {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (T : Finset (Fin m))
    (hT : T.card ≤ k)
    (hW : ∀ i ∉ T, ∀ j, W i j = 0) : (compress k W T)ᵀ * compress k W T = Wᵀ * W := by
  ext j l
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← sum_compress W T hT hW (fun r => r j * r l) (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [compress]

theorem compress_sum {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (T : Finset (Fin m))
    (hT : T.card ≤ k)
    (hW : ∀ i ∉ T, ∀ j, W i j = 0) (j : Fin n) : ∑ a, compress k W T a j = ∑ i, W i j := by
  rw [← sum_compress W T hT hW (fun r => r j) (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [compress]

/-- The column sums of the rows on the support of a word of the annihilator are even. -/
theorem even_support_sum {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℤ} {v : Fin m → ZMod 2}
    (hv : v ∈ annihilator X)
    (j : Fin n) : 2 ∣ ∑ i, (if v i ≠ 0 then X i j else 0) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  calc ((∑ i, (if v i ≠ 0 then X i j else 0) : ℤ) : ZMod 2) = ∑ i, v i * (X i j : ZMod 2) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases zmod2_cases (v i) with h | h <;> simp [h]
    _ = 0 := mem_annihilator.mp hv j

/-- **Even rows.** If the rows of `X : ℤ^{m×n}` in a set `T` of at most `k + 1` rows have even
column sums, and the other rows are at most `l`, then `Xᵀ X` is represented by `K ⊥ I_l` for `K` as
in `represents_of_halves`: the rows in `T` lie in `D_{|T|} ⊆ D_{k+1} ⊂ K`, the others in `I_l`. -/
theorem represents_of_even_rows_general {m n r k l : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (P : Matrix (Fin r) (Fin (k + 1)) ℤ)
    (hP : Pᵀ * K * P = (4 : ℤ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ))
    (hrow : ∀ a b, 2 ∣ P a b - P a 0) (X : Matrix (Fin m) (Fin n) ℤ) (T : Finset (Fin m))
    (hk : T.card ≤ k + 1) (hl : Tᶜ.card ≤ l) (heven : ∀ j, 2 ∣ ∑ i ∈ T, X i j) :
    ∃ (A : Matrix (Fin r) (Fin n) ℤ) (B : Matrix (Fin l) (Fin n) ℤ),
        Aᵀ * K * A + Bᵀ * B = Xᵀ * X := by
  classical
  set Z : Matrix (Fin m) (Fin n) ℤ := fun i j => if i ∈ T then X i j else 0
  set W : Matrix (Fin m) (Fin n) ℤ := fun i j => if i ∈ T then 0 else X i j
  have hZ : ∀ i ∉ T, ∀ j, Z i j = 0 := by intro i hi j; simp [Z, hi]
  have hW : ∀ i ∉ Tᶜ, ∀ j, W i j = 0 := by
    intro i hi j; simp only [Finset.mem_compl, not_not] at hi; simp [W, hi]
  obtain ⟨A, hA⟩ := represents_of_halves K P hP hrow (compress (k + 1) Z T) fun j => by
    rw [compress_sum Z T hk hZ j]; simpa [Z, Finset.sum_ite_mem] using heven j
  refine ⟨A, compress l W Tᶜ, ?_⟩
  rw [hA, compress_gram Z T hk hZ, compress_gram W Tᶜ hl hW]
  ext j l
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ T <;> simp [Z, W, h]

/-- **Even rows**, for `E₈ ⊥ I₈` and `X : ℤ^{11×n}`: a set `T` of 3 to 8 rows of even column sums.
-/
theorem represents_of_even_rows {n : ℕ} (X : Matrix (Fin 11) (Fin n) ℤ) (T : Finset (Fin 11))
    (h3 : 3 ≤ T.card)
    (h8 : T.card ≤ 8) (heven : ∀ k, 2 ∣ ∑ i ∈ T, X i k) :
    ∃ (A : Matrix (Fin 8) (Fin n) ℤ) (B : Matrix (Fin 8) (Fin n) ℤ), Aᵀ * G * A + Bᵀ * B = Xᵀ * X :=
  represents_of_even_rows_general G P8 P8_gram P8_row X T h8
    (by rw [Finset.card_compl, Fintype.card_fin]; omega) heven

/-- **Step 2**: a word of weight `s ≤ 8` gives `ℓ ⊆ D_s ⊥ I_{11−s}`, represented by `E₈ ⊥ I₈`. -/
theorem represents_of_weight_le8 (X : Matrix (Fin 11) (Fin 8) ℤ) (v : Fin 11 → ZMod 2)
    (hv : v ∈ annihilator X)
    (h3 : 3 ≤ weight v) (h8 : weight v ≤ 8) :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℤ, Aᵀ * G * A + Bᵀ * B = Xᵀ * X :=
  represents_of_even_rows X (Finset.univ.filter fun i => v i ≠ 0) h3 h8 fun k => by
    simpa [Finset.sum_filter] using even_support_sum hv k

end KimKimOh.Classification.Sufficiency8
