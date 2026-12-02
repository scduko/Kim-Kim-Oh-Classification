import KimKimOh.Classification.Sufficiency7.Index2
import KimKimOh.Classification.Sufficiency8

/-!
# `E₇ ⊥ I₈` is 7-universal (Oh, Theorem 3.3)

A lattice `ℓ` of rank 7 is represented by `I₁₀` over every `ℤ_p` (`TwoAdicI.represents7`), hence by
`I₁₀` or by `E₈ ⊥ I₂`, the two classes of the genus of `I₁₀` (O'Meara 106:13, QuadFormsKB's
`cover_ten`; `represents_I10_or_E8`).

* `ℓ ⊆ I₁₀`: the annihilator of `ℓ` modulo 2 has a word of weight `2 ≤ s ≤ 6`
  (`exists_weight_two_six`), so `ℓ ⊆ D_s ⊥ I_{10−s}` with `D_s ⊆ D₆ ⊂ E₇` (`P7`; `represents_I10`).
* `ℓ ⊆ E₈ ⊥ I₂`: the projection to `E₈` has rank at most 7, so it lies in a copy of `E₇ ⊥ A₁` or
  of `D₈` (`represents_E8_corank`). In the first case `ℓ → E₇ ⊥ I₄`; in the second
  `ℓ → I₈ ⊥ I₂ = I₁₀`.

Oh states the first case as "easy to check by Lemma 2.2(1)"; the word of weight at most 6 is what
it needs.
-/

open Matrix QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.Lattices QuadFormsKB.LocalDensity

namespace KimKimOh.Classification.Sufficiency7

open GramLattice KimOh9 EvenCoords Classification.Sufficiency8

/-! ### `I₁₀` -/

/-- `2 eᵢ ∈ D₆ ⊂ E₇`: `x ↦ P7 x / 2` maps `D₆` into `E₇` (`scripts/classification/oh7/p7.py`). -/
def P7 : Matrix (Fin 7) (Fin 6) ℤ :=
  !![-2, -2, 0, 0, 0, 0; -3, -1, -1, -1, -1, -1; -3, -3, -1, -1, -1, -1; -4, -4, -2, -2, -2, -2;
    -3, -3, -3, -1, -1, -1; -2, -2, -2, -2, 0, 0; -1, -1, -1, -1, -1, 1]

theorem P7_gram : P7ᵀ * G7 * P7 = (4 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide +kernel

theorem P7_row : ∀ a b, 2 ∣ P7 a b - P7 a 0 := by decide

/-- **Sublattices of `I₁₀` of rank 7** are represented by `E₇ ⊥ I₈`. -/
theorem represents_I10 (X : Matrix (Fin 10) (Fin 7) ℤ) :
    ∃ (A : Matrix (Fin 7) (Fin 7) ℤ) (B : Matrix (Fin 8) (Fin 7) ℤ),
    Aᵀ * G7 * A + Bᵀ * B = Xᵀ * X := by
  obtain ⟨v, hv, h2, h6⟩ := exists_weight_two_six X
  refine represents_of_even_rows_general G7 P7 P7_gram P7_row X
    (Finset.univ.filter fun i => v i ≠ 0) h6 ?_
    fun k => by simpa [Finset.sum_filter] using even_support_sum hv k
  rw [Finset.card_compl, Fintype.card_fin]
  unfold weight at h2
  omega

/-! ### The genus of `I₁₀` -/

/-- `E₈ ⊥ I₂`, in QuadFormsKB's coordinates. -/
abbrev gE2 : Matrix (Fin 10) (Fin 10) ℤ := ConwaySloane.Mass.sumI e8Data.G 2

theorem gE2_transpose : gE2ᵀ = gE2 := by decide +kernel

theorem gram_standardLattice10 : (standardLattice 10).gram = 1 := by
  ext i j; simp [standardLattice, diagonalLattice, Matrix.one_apply]

/-- **The genus of `I₁₀`.** A lattice of rank 7 is represented by `I₁₀` or by `E₈ ⊥ I₂`. -/
theorem represents_I10_or_E8 (ℓ : GramLattice (Fin 7)) :
    (standardLattice 10).Represents ℓ ∨ ∃ X : Matrix (Fin 10) (Fin 7) ℤ, Xᵀ * gE2 * X = ℓ.gram := by
  have hg : (1 : Matrix (Fin 10) (Fin 10) ℤ) =
      (standardLattice 10).gram.submatrix (Equiv.refl _) (Equiv.refl _) := by
    rw [gram_standardLattice10]; rfl
  have hloc : ∀ (p : ℕ) [Fact p.Prime], Watson1963.RepOver ℤ_[p] (ofMatrixZ 1) (ofMatrixZ ℓ.gram) :=
    fun p _ => representsOver_of_locallyRepresents (standardLattice 10) (Equiv.refl _) 1 hg ℓ p (by
      rw [gram_standardLattice10]; exact TwoAdicI.represents7 ℓ.gram ℓ.gram_isSymm.eq
          ℓ.gram_det_pos.ne' p Fact.out)
  obtain ⟨f', hgen, hr⟩ := Watson1963.exists_sameGenus_rep (posDef_ofMatrixZ_one 10)
    (posDef_ofMatrixZ ℓ) hloc
  rw [← sumSq_eq_ofMatrixZ_one] at hgen
  rcases cover_ten hgen with h | h
  · left
    refine represents_of_represents (standardLattice 10) (Equiv.refl _) 1 hg ℓ ?_
    rw [← sumSq_eq_ofMatrixZ_one]
    exact Watson1963.Rep.of_intEquiv_left (IsometricGL.symm h) hr
  · right
    exact matrix_of_represents gE2_transpose ℓ
        (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm h) hr)

/-! ### Block splittings -/

/-- The `E₈` coordinates of `E₈ ⊥ I₂`. -/
def QA2 : Matrix (Fin 8) (Fin 10) ℤ :=
  Matrix.of fun (a : Fin 8) (r : Fin 10) => if r.val = a.val then 1 else 0

/-- The `I₂` coordinates of `E₈ ⊥ I₂`. -/
def QB2 : Matrix (Fin 2) (Fin 10) ℤ :=
  Matrix.of fun (a : Fin 2) (r : Fin 10) => if r.val = a.val + 8 then 1 else 0

theorem gE2_split : QA2ᵀ * G * QA2 + QB2ᵀ * QB2 = gE2 := by decide +kernel

/-- The `E₇` coordinates of `E₇ ⊥ I₂`. -/
def EA9 : Matrix (Fin 7) (Fin 9) ℤ :=
  Matrix.of fun (a : Fin 7) (r : Fin 9) => if r.val = a.val then 1 else 0

/-- The `I₂` coordinates of `E₇ ⊥ I₂`. -/
def EB9 : Matrix (Fin 2) (Fin 9) ℤ :=
  Matrix.of fun (a : Fin 2) (r : Fin 9) => if r.val = a.val + 7 then 1 else 0

theorem K9_split : EA9ᵀ * G7 * EA9 + EB9ᵀ * EB9 = K9 := by decide +kernel

/-- The `E₇` coordinates of `E₇ ⊥ I₈`. -/
def PA7 : Matrix (Fin 7) (Fin 15) ℤ :=
  Matrix.of fun (a : Fin 7) (r : Fin 15) => if r.val = a.val then 1 else 0

/-- The `I₈` coordinates of `E₇ ⊥ I₈`. -/
def PB8 : Matrix (Fin 8) (Fin 15) ℤ :=
  Matrix.of fun (a : Fin 8) (r : Fin 15) => if r.val = a.val + 7 then 1 else 0

theorem gramE7I8_split : (orthogonalSumFin rootE7 (standardLattice 8)).gram =
    PA7ᵀ * G7 * PA7 + PB8ᵀ * PB8 := by
  decide +kernel

theorem PA7_PA7 : PA7 * PA7ᵀ = 1 := by decide +kernel
theorem PA7_PB8 : PA7 * PB8ᵀ = 0 := by decide +kernel
theorem PB8_PA7 : PB8 * PA7ᵀ = 0 := by decide +kernel
theorem PB8_PB8 : PB8 * PB8ᵀ = 1 := by decide +kernel

/-- `E₇ ⊥ I₈` represents `Aᵀ G₇ A + Bᵀ B`. -/
theorem represents_E7I8 (S : GramLattice (Fin 7)) (A : Matrix (Fin 7) (Fin 7) ℤ)
    (B : Matrix (Fin 8) (Fin 7) ℤ)
    (h : Aᵀ * G7 * A + Bᵀ * B = S.gram) :
    (orthogonalSumFin rootE7 (standardLattice 8)).Represents S := by
  set X := PA7ᵀ * A + PB8ᵀ * B
  have hA : PA7 * X = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PA7_PA7, PA7_PB8, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  have hB : PB8 * X = B := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PB8_PA7, PB8_PB8, Matrix.one_mul,
      Matrix.zero_mul, zero_add]
  refine ⟨X, ?_⟩
  rw [gramE7I8_split, ← h, ← hA, ← hB]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]

/-- **`E₇ ⊥ I₈` is 7-universal** (Oh, Theorem 3.3). -/
theorem isUniversal_E7I8 : (orthogonalSumFin rootE7 (standardLattice 8)).IsUniversal 7 := by
  refine isUniversal_of_rank _ 7 fun S => ?_
  rcases represents_I10_or_E8 S with ⟨X, hX⟩ | ⟨X, hX⟩
  · rw [gram_standardLattice10, Matrix.mul_one] at hX
    obtain ⟨A, B, hAB⟩ := represents_I10 X
    exact represents_E7I8 S A B (hAB.trans hX)
  · have hsplit : (QA2 * X)ᵀ * G * (QA2 * X) + (QB2 * X)ᵀ * (QB2 * X) = S.gram := by
      rw [← hX, ← gE2_split]
      simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]
    rcases represents_E8_corank (QA2 * X) with ⟨Z, hZ⟩ | ⟨Z, hZ⟩
    · obtain ⟨B, hB⟩ := exists_I8 (EB9 * Z) (QB2 * X) (by norm_num)
      refine represents_E7I8 S (EA9 * Z) B ?_
      rw [hB, ← hsplit, ← hZ, ← K9_split, ← add_assoc]
      congr 1
      simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]
    · obtain ⟨A, B, hAB⟩ := represents_I10 (stack Z (QB2 * X))
      exact represents_E7I8 S A B (by rw [hAB, stack_gram, hZ, hsplit])

end KimKimOh.Classification.Sufficiency7
