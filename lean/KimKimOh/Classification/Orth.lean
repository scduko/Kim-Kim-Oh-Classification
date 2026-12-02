import KimKimOh.Classification.Split
import KimKimOh.Classification.Lattices

/-!
# Orthogonal sums and the standard lattices

* `orthogonalSum_bilinearForm`, `orthogonalSum_quadraticForm`: pairings in `L ⊥ M` add over the
  summands.
* `standard_bilinearForm`, `standard_quadraticForm`: in `Iₖ`, the pairing is the dot product.
* `represents_orthogonalSum_iff`: a representation by `L ⊥ M` is a pair of families.
* `isometric_of_submatrix`: a relabelling of the basis is an isometry; associativity of
  orthogonal sums, `Iₐ ⊥ I_b ≅ I_{a+b}`, and `orthogonalSumFin L M ≅ L ⊥ M`.
-/

namespace KimKimOh

open Matrix

namespace GramLattice

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem orthogonalSum_bilinearForm (L : GramLattice ι) (M : GramLattice κ) (u v : ι ⊕ κ → ℤ) :
    (L.orthogonalSum M).bilinearForm u v =
    L.bilinearForm (u ∘ Sum.inl) (v ∘ Sum.inl) + M.bilinearForm (u ∘ Sum.inr) (v ∘ Sum.inr) := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (Sum.elim_comp_inl_inr v).symm
  have hu : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := (Sum.elim_comp_inl_inr u).symm
  simp only [bilinearForm, orthogonalSum_gram]
  conv_lhs => rw [hu, hv]
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp

theorem orthogonalSum_quadraticForm (L : GramLattice ι) (M : GramLattice κ) (v : ι ⊕ κ → ℤ) :
    (L.orthogonalSum M).quadraticForm v =
    L.quadraticForm (v ∘ Sum.inl) + M.quadraticForm (v ∘ Sum.inr) :=
  orthogonalSum_bilinearForm L M v v

/-- A representation by `L ⊥ M` is a pair of families whose pairings add up. -/
theorem represents_orthogonalSum_iff (L : GramLattice ι) (M : GramLattice κ) (S : GramLattice μ) :
    (L.orthogonalSum M).Represents S ↔ ∃ (x : μ → ι → ℤ) (y : μ → κ → ℤ),
      ∀ i j, L.bilinearForm (x i) (x j) + M.bilinearForm (y i) (y j) = S.gram i j := by
  rw [represents_iff_vectors]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun i => v i ∘ Sum.inl, fun i => v i ∘ Sum.inr, fun i j => ?_⟩
    rw [← hv, orthogonalSum_bilinearForm]
  · rintro ⟨x, y, h⟩
    refine ⟨fun i => Sum.elim (x i) (y i), fun i j => ?_⟩
    rw [orthogonalSum_bilinearForm, ← h]
    rfl

end GramLattice

/-! ### The standard lattices -/

theorem standard_bilinearForm (k : ℕ) (u v : Fin k → ℤ) : (standardLattice k).bilinearForm u v =
    ∑ i, u i * v i := by
  simp [GramLattice.bilinearForm, standardLattice, diagonalLattice, dotProduct]

theorem standard_quadraticForm (k : ℕ) (v : Fin k → ℤ) : (standardLattice k).quadraticForm v =
    ∑ i, v i ^ 2 := by
  simp [GramLattice.quadraticForm, standard_bilinearForm, sq]

theorem diagonalLatticeFin_bilinearForm {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, 0 < d i)
    (u v : Fin n → ℤ) :
    (diagonalLatticeFin d hd).bilinearForm u v = ∑ i, d i * u i * v i := by
  simp [GramLattice.bilinearForm, diagonalLatticeFin, diagonalLattice, mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

namespace GramLattice

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- `L ⊥ M` represents `M`, via the second summand. -/
theorem represents_orthogonalSum_right [DecidableEq κ] (L : GramLattice ι) (M : GramLattice κ) :
    (L.orthogonalSum M).Represents M :=
  ⟨Matrix.of fun p i => Sum.elim (fun _ => 0) (fun a => if a = i then 1 else 0) p, by
    ext i j
    simp [Matrix.mul_apply, fromBlocks, Fintype.sum_sum_type, Function.swap]⟩

/-- A relabelling of the basis is an isometry. -/
theorem isometric_of_submatrix [DecidableEq ι] [DecidableEq κ] (L : GramLattice ι)
    (M : GramLattice κ) (e : κ ≃ ι) (h : M.gram = L.gram.submatrix e e) : L.Isometric M := by
  have := L.isometric_reindex e.symm
  obtain ⟨X, hX, Y, hXY⟩ := this
  refine ⟨X, ?_, Y, hXY⟩
  rw [hX, h]
  rfl

@[simp] theorem orthogonalSumFin_gram_apply {a b : ℕ} (L : GramLattice (Fin a))
    (M : GramLattice (Fin b))
    (i j : Fin a ⊕ Fin b) :
    (orthogonalSumFin L M).gram (finSumFinEquiv i) (finSumFinEquiv j) =
        (L.orthogonalSum M).gram i j := by
  simp [orthogonalSumFin]

theorem isometric_orthogonalSumFin {a b : ℕ} (L : GramLattice (Fin a)) (M : GramLattice (Fin b)) :
    (L.orthogonalSum M).Isometric (orthogonalSumFin L M) :=
  (L.orthogonalSum M).isometric_reindex finSumFinEquiv

/-- `(A ⊥ B) ⊥ C ≅ A ⊥ (B ⊥ C)`. -/
theorem isometric_orthogonalSum_assoc [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (A : GramLattice ι) (B : GramLattice κ) (C : GramLattice μ) :
    ((A.orthogonalSum B).orthogonalSum C).Isometric (A.orthogonalSum (B.orthogonalSum C)) := by
  refine isometric_of_submatrix _ _ (Equiv.sumAssoc ι κ μ).symm ?_
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> rfl

/-- `L ⊥ M ≅ L' ⊥ M` when `L ≅ L'`. -/
theorem Isometric.orthogonalSum_left [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    {L : GramLattice ι} {L' : GramLattice κ} (h : L.Isometric L') (M : GramLattice μ) :
    (L.orthogonalSum M).Isometric (L'.orthogonalSum M) := by
  obtain ⟨X, hX, Y, hXY⟩ := h
  refine ⟨fromBlocks X 0 0 1, ?_, fromBlocks Y 0 0 1, ?_⟩
  · simp [fromBlocks_transpose, fromBlocks_multiply, hX]
  · simp [fromBlocks_multiply, hXY, fromBlocks_one]

/-- `L ⊥ M ≅ L ⊥ M'` when `M ≅ M'`. -/
theorem Isometric.orthogonalSum_right [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (L : GramLattice ι) {M : GramLattice κ} {M' : GramLattice μ} (h : M.Isometric M') :
    (L.orthogonalSum M).Isometric (L.orthogonalSum M') := by
  obtain ⟨X, hX, Y, hXY⟩ := h
  refine ⟨fromBlocks 1 0 0 X, ?_, fromBlocks 1 0 0 Y, ?_⟩
  · simp [fromBlocks_transpose, fromBlocks_multiply, hX]
  · simp [fromBlocks_multiply, hXY, fromBlocks_one]

end GramLattice

/-- `Iₐ ⊥ I_b ≅ I_{a+b}`. -/
theorem isometric_standard_add (a b : ℕ) :
    ((standardLattice a).orthogonalSum (standardLattice b)).Isometric
    (standardLattice (a + b)) := by
  refine GramLattice.isometric_of_submatrix _ _ finSumFinEquiv.symm ?_
  ext i j
  simp only [standardLattice, diagonalLattice, submatrix_apply, GramLattice.orthogonalSum_gram]
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [diagonal_apply, fromBlocks, Matrix.one_apply]
  · simp [diagonal_apply, fromBlocks, Fin.ext_iff]
    omega
  · simp [diagonal_apply, fromBlocks, Fin.ext_iff]
    omega
  · simp [diagonal_apply, fromBlocks, Matrix.one_apply]

end KimKimOh
