import KimKimOh.Genus.PiecesA2
import KimKimOh.Classification.LatticesE

/-!
# Notation for the sublattices of `A₂ ⊥ I₈`

* `gE7gI7`: the Gram matrix of `E₇g ⊥ I₇` (`gluedE7 ⊥ I₇`), the third 7-universal lattice of rank
  15;
* `block M`: the block matrix `A₂ ⊥ M` (`A₂` in the first two coordinates), with
  `Wᵀ (block M) W = W₂ᵀ A₂ W₂ + W₈ᵀ M W₈` (`block_apply`);
* `standardK k`: the indicator of the first `k` coordinates.
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

/-- `E₇g ⊥ I₇`. -/
abbrev gE7gI7 : Matrix (Fin 15) (Fin 15) ℤ := (orthogonalSumFin gluedE7 (standardLattice 7)).gram

/-- The Gram matrix of `A₂`. -/
def gA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- `A₂ ⊥ M`. -/
def block (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin (2 + 8)) (Fin (2 + 8)) ℤ :=
  Matrix.of fun r s => Fin.addCases (m := 2) (n := 8)
    (fun r' => Fin.addCases (m := 2) (n := 8) (fun s' => gA2 r' s') (fun _ => 0) s)
    (fun r' => Fin.addCases (m := 2) (n := 8) (fun _ => 0) (fun s' => M r' s') s) r

theorem block_apply {n : ℕ} (M : Matrix (Fin 8) (Fin 8) ℤ) (W : Matrix (Fin (2 + 8)) (Fin n) ℤ)
    (i j : Fin n) :
    (Wᵀ * block M * W) i j =
      ((Matrix.of fun (a : Fin 2) (l : Fin n) => W (Fin.castAdd 8 a) l)ᵀ * gA2 *
        Matrix.of fun (a : Fin 2) (l : Fin n) => W (Fin.castAdd 8 a) l) i j +
      ((Matrix.of fun (a : Fin 8) (l : Fin n) => W (Fin.natAdd 2 a) l)ᵀ * M *
        Matrix.of fun (a : Fin 8) (l : Fin n) => W (Fin.natAdd 2 a) l) i j := by
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_add, block,
    Fin.addCases_left,
    Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- The indicator of the first `k` coordinates. -/
def standardK (k : ℕ) (a : Fin 8) : ℤ := if (a : ℕ) < k then 1 else 0

end KimKimOh.Classification.Sufficiency7
