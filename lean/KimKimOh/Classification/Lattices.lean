import KimKimOh.GramLattice.Isometry
import KimKimOh.Lattices
import Mathlib.Data.Rat.Cast.Order

/-!
# The lattices of the classification

The lattices on the lists of Kim–Kim–Oh, as Gram matrices indexed by `Fin r` (the exceptional
lattices of Oh's lists are in `Classification/LatticesE.lean`).

* `ofLDL`: a lattice from an integer Gram matrix with a rational factorization
  `G = Uᵀ diag(d) U`, `d > 0`, `V U = 1`, all checked by the kernel (`posDef_of_ldlQ`).
* The blocks `[2,1,3]`, `[2,1,2,1,2]` and `[2,1,2,1,3]`.
* `orthogonalSumFin L M`: the orthogonal sum indexed by `Fin (a + b)`; `diagonalLatticeFin d`: the
  diagonal lattice.
-/

namespace KimKimOh

open Matrix GramLattice

/-- Positive definiteness from a rational factorization `G = Uᵀ diag(d) U` with `d > 0` and a
left inverse `V` of `U`. -/
theorem posDef_of_ldlQ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (U V : Matrix (Fin n) (Fin n) ℚ)
    (d : Fin n → ℚ) (hVU : V * U = 1) (hG : G.map (Int.cast : ℤ → ℚ) = Uᵀ * diagonal d * U)
    (hd : ∀ i, 0 < d i) : (G.map (Int.cast : ℤ → ℝ)).PosDef := by
  have e : G.map (Int.cast : ℤ → ℝ) = (G.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) := by
    ext i j
    simp
  refine posDef_of_ldl (U := U.map (Rat.castHom ℝ)) (V := V.map (Rat.castHom ℝ))
    (d := fun i => (d i : ℝ)) (fun i => by exact_mod_cast hd i) ?_ ?_
  · have : (V * U).map (Rat.castHom ℝ) = (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ) :=
      by rw [hVU]
    rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
  · rw [e, hG, Matrix.map_mul, Matrix.map_mul, transpose_map, diagonal_map (map_zero _)]
    rfl

/-- A lattice from an integer Gram matrix with a kernel-checked rational `LDLᵀ` factorization. -/
def ofLDL {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (U V : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (hVU : V * U = 1) (hG : G.map (Int.cast : ℤ → ℚ) = Uᵀ * diagonal d * U)
    (hd : ∀ i, 0 < d i) : GramLattice (Fin n) where
  gram := G
  posDef := posDef_of_ldlQ G U V d hVU hG hd

/-- The orthogonal sum `L ⊥ M`, indexed by `Fin (a + b)`. -/
def orthogonalSumFin {a b : ℕ} (L : GramLattice (Fin a)) (M : GramLattice (Fin b)) :
    GramLattice (Fin (a + b)) :=
  (L.orthogonalSum M).reindex finSumFinEquiv

/-- The diagonal lattice `⟨d₀, …, d_{n-1}⟩`. -/
def diagonalLatticeFin {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, 0 < d i := by decide) :
    GramLattice (Fin n) :=
  diagonalLattice d hd

/-! ### The blocks -/

set_option maxRecDepth 10000

/-- The binary lattice `[2, 1, 3]` (determinant 5). -/
def bracket213 : GramLattice (Fin 2) :=
  ofLDL !![2, 1; 1, 3]
    !![1, 1 / 2; 0, 1]
    !![1, -1 / 2; 0, 1]
    ![2, 5 / 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The binary lattice `[2, 1, 4]` (determinant 7). -/
def bracket214 : GramLattice (Fin 2) :=
  ofLDL !![2, 1; 1, 4]
    !![1, 1 / 2; 0, 1]
    !![1, -1 / 2; 0, 1]
    ![2, 7 / 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The ternary lattice `[2, 1, 2, 1, 2] ≅ A₃` (determinant 4). -/
def bracket21212 : GramLattice (Fin 3) :=
  ofLDL !![2, 1, 0; 1, 2, 1; 0, 1, 2]
    !![1, 1 / 2, 0; 0, 1, 2 / 3; 0, 0, 1]
    !![1, -1 / 2, 1 / 3; 0, 1, -2 / 3; 0, 0, 1]
    ![2, 3 / 2, 4 / 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The ternary lattice `[2, 1, 2, 1, 3]` (determinant 7). -/
def bracket21213 : GramLattice (Fin 3) :=
  ofLDL !![2, 1, 0; 1, 2, 1; 0, 1, 3]
    !![1, 1 / 2, 0; 0, 1, 2 / 3; 0, 0, 1]
    !![1, -1 / 2, 1 / 3; 0, 1, -2 / 3; 0, 0, 1]
    ![2, 3 / 2, 7 / 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end KimKimOh
