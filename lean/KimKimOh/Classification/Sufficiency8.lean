import KimKimOh.Classification.Sufficiency8.Hard
import KimKimOh.Classification.Candidates8
import KimKimOh.Classification.Sufficiency
import KimKimOh.Genus.TwoAdicI.Local
import KimKimOh.Genus.KimOh9
import QuadFormsKB.Literature.OMeara.Sec106Rank13

/-!
# The classification for `n = 8` (Oh, Theorem 3.1)

`E₈ ⊥ I₈` is 8-universal. A lattice `ℓ` of rank 8 is represented by `I₁₁` over every `ℤ_p`
(`TwoAdicI.represents8`), hence by a lattice in the genus of `I₁₁`, which consists of the classes of
`I₁₁` and `E₈ ⊥ I₃` (O'Meara 106:13, QuadFormsKB's `cover_eleven`; `represents_I11_or_E8`). If `I₁₁`
represents `ℓ`, so does `E₈ ⊥ I₈` (`represents_I11`, the repaired Theorem 3.1 of Oh);
`E₈ ⊥ I₃ ⊂ E₈ ⊥ I₈`. With the candidates (`Classification.candidates_8`) this gives
`ClassificationStatement 8 16 Classification.list8`.
-/

open Matrix QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.Lattices QuadFormsKB.LocalDensity

namespace KimKimOh.Classification.Sufficiency8

open GramLattice KimOh9

open KimKimOh.Classification  -- the lists and statements for `n ≤ 5`

/-- `E₈ ⊥ I₃`, in QuadFormsKB's coordinates. -/
abbrev gE3 : Matrix (Fin 11) (Fin 11) ℤ := ConwaySloane.Mass.sumI e8Data.G 3

theorem gE3_transpose : gE3ᵀ = gE3 := by decide +kernel

theorem gram_standardLattice11 : (standardLattice 11).gram = 1 := by
  ext i j; simp [standardLattice, diagonalLattice, Matrix.one_apply]

/-- **The genus of `I₁₁`.** A lattice of rank 8 is represented by `I₁₁` or by `E₈ ⊥ I₃`. -/
theorem represents_I11_or_E8 (ℓ : GramLattice (Fin 8)) :
    (standardLattice 11).Represents ℓ ∨ ∃ X : Matrix (Fin 11) (Fin 8) ℤ, Xᵀ * gE3 * X = ℓ.gram := by
  have hg : (1 : Matrix (Fin 11) (Fin 11) ℤ) =
      (standardLattice 11).gram.submatrix (Equiv.refl _) (Equiv.refl _) := by
    rw [gram_standardLattice11]; rfl
  have hloc : ∀ (p : ℕ) [Fact p.Prime], Watson1963.RepOver ℤ_[p] (ofMatrixZ 1) (ofMatrixZ ℓ.gram) :=
    fun p _ => representsOver_of_locallyRepresents (standardLattice 11) (Equiv.refl _) 1 hg ℓ p (by
      rw [gram_standardLattice11]; exact TwoAdicI.represents8 ℓ.gram ℓ.gram_isSymm.eq
          ℓ.gram_det_pos.ne' p Fact.out)
  obtain ⟨f', hgen, hr⟩ := Watson1963.exists_sameGenus_rep (posDef_ofMatrixZ_one 11)
    (posDef_ofMatrixZ ℓ) hloc
  rw [← sumSq_eq_ofMatrixZ_one] at hgen
  rcases cover_eleven hgen with h | h
  · left
    refine represents_of_represents (standardLattice 11) (Equiv.refl _) 1 hg ℓ ?_
    rw [← sumSq_eq_ofMatrixZ_one]
    exact Watson1963.Rep.of_intEquiv_left (IsometricGL.symm h) hr
  · right
    exact matrix_of_represents gE3_transpose ℓ
        (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm h) hr)

/-! ### `E₈ ⊥ I₃` and `E₈ ⊥ I₈` -/

/-- The `E₈` coordinates of `E₈ ⊥ I₃`. -/
def QA : Matrix (Fin 8) (Fin 11) ℤ :=
  Matrix.of fun (a : Fin 8) (r : Fin 11) => if r.val = a.val then 1 else 0

/-- The `I₃` coordinates of `E₈ ⊥ I₃`, in the first rows of `I₈`. -/
def QB : Matrix (Fin 8) (Fin 11) ℤ :=
  Matrix.of fun (a : Fin 8) (r : Fin 11) => if r.val = a.val + 8 then 1 else 0

theorem gE3_split : QAᵀ * G * QA + QBᵀ * QB = gE3 := by decide +kernel

/-- The `E₈` coordinates of `E₈ ⊥ I₈`. -/
def PA : Matrix (Fin 8) (Fin 16) ℤ :=
  Matrix.of fun (a : Fin 8) (r : Fin 16) => if r.val = a.val then 1 else 0

/-- The `I₈` coordinates of `E₈ ⊥ I₈`. -/
def PB : Matrix (Fin 8) (Fin 16) ℤ :=
  Matrix.of fun (a : Fin 8) (r : Fin 16) => if r.val = a.val + 8 then 1 else 0

theorem gramE8I8_split : (orthogonalSumFin rootE8 (standardLattice 8)).gram =
    PAᵀ * G * PA + PBᵀ * PB := by decide +kernel

theorem PA_PA : PA * PAᵀ = 1 := by decide +kernel
theorem PA_PB : PA * PBᵀ = 0 := by decide +kernel
theorem PB_PA : PB * PAᵀ = 0 := by decide +kernel
theorem PB_PB : PB * PBᵀ = 1 := by decide +kernel

/-- `E₈ ⊥ I₈` represents `Aᵀ G A + Bᵀ B`. -/
theorem represents_E8I8 (S : GramLattice (Fin 8)) (A B : Matrix (Fin 8) (Fin 8) ℤ)
    (h : Aᵀ * G * A + Bᵀ * B = S.gram) :
    (orthogonalSumFin rootE8 (standardLattice 8)).Represents S := by
  set X := PAᵀ * A + PBᵀ * B
  have hA : PA * X = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PA_PA, PA_PB, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  have hB : PB * X = B := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PB_PA, PB_PB, Matrix.one_mul,
      Matrix.zero_mul, zero_add]
  refine ⟨X, ?_⟩
  rw [gramE8I8_split, ← h, ← hA, ← hB]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]

/-- **`E₈ ⊥ I₈` is 8-universal.** -/
theorem isUniversal_E8I8 : (orthogonalSumFin rootE8 (standardLattice 8)).IsUniversal 8 := by
  refine isUniversal_of_rank _ 8 fun S => ?_
  rcases represents_I11_or_E8 S with ⟨X, hX⟩ | ⟨X, hX⟩
  · rw [gram_standardLattice11, Matrix.mul_one] at hX
    obtain ⟨A, B, hAB⟩ := represents_I11 X
    exact represents_E8I8 S A B (hAB.trans hX)
  · refine represents_E8I8 S (QA * X) (QB * X) ?_
    rw [← hX, ← gE3_split]
    simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]

/-- **Oh, Corollary 3.2: `E₈ ⊥ I₇` is 7-universal.** For `S` of rank 7, `E₈ ⊥ I₈` represents
`⟨1⟩ ⊥ S`; `E₈` has no vector of norm 1, so the unit vector lies in `I₈` (`represents_complement`).
-/
theorem isUniversal_E8I7 : (orthogonalSumFin rootE8 (standardLattice 7)).IsUniversal 7 := by
  have hE8 : ∀ y, rootE8.quadraticForm y ≠ 1 := fun y h => by
    have := even_quadraticForm rootE8 rootE8_even y
    rw [h] at this
    exact absurd this (by decide)
  refine isUniversal_of_rank _ 7 fun S => ?_
  have h1 : ((standardLattice 8).orthogonalSum rootE8).Represents
      ((standardLattice 1).orthogonalSum S) :=
    ((isometric_orthogonalSum_comm _ _).trans (isometric_orthogonalSumFin _ _)).represents.trans
      ((isUniversal_E8I8 le_rfl (orthogonalSumFin (standardLattice 1) S)).trans
      (isometric_orthogonalSumFin _ _).symm.represents)
  obtain ⟨-, h2⟩ := represents_complement 1 rootE8 hE8 S h1
  exact ((isometric_orthogonalSumFin _ _).symm.trans
      (isometric_orthogonalSum_comm _ _)).represents.trans h2

end KimKimOh.Classification.Sufficiency8

namespace KimKimOh.Classification

/-- **The classification for `n = 8`** (Oh, Theorem 3.1). -/
theorem classification_8 : ClassificationStatement 8 16 list8 :=
  classificationStatement_of candidates_8 fun M hM => by
    simp only [list8, List.mem_singleton] at hM
    exact hM ▸ Sufficiency8.isUniversal_E8I8

end KimKimOh.Classification
