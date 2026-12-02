import KimKimOh.Classification.Lattices
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# The root lattices `Aₙ`

`rootLatticeA n` is the root lattice `Aₙ` of rank `n`: the sublattice of `I_{n+1}` spanned by
`e_j - e_{j+1}` for `j < n` (`rootEmbeddingA n`). Its Gram matrix is Mathlib's Cartan matrix
`CartanMatrix.A n` (`rootLatticeA_gram`).

The lattices `A₁ = ⟨2⟩` and `A₂` of the paper (`rootA1`, `rootA2`, `KimKimOh/Lattices.lean`) are
this construction (`rootLatticeA_eq_rootA1`, `rootLatticeA_eq_rootA2`), as is Oh's `A₆`
(`rootLatticeA_eq_rootA6`, `KimKimOh/Classification/Candidates6.lean`); Kim–Kim–Oh's
`[2, 1, 2, 1, 2]` is `A₃` (`bracket21212_isometric_rootLatticeA3`).
-/

namespace KimKimOh

open Matrix GramLattice

/-- The matrix with columns `e_j - e_{j+1}` for `j < n`: the embedding of `Aₙ` into `I_{n+1}`. -/
def rootEmbeddingA (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j.castSucc then 1 else 0) - (if i = j.succ then 1 else 0)

/-- The pairings of the columns of `rootEmbeddingA n` are the entries of the Cartan matrix of
type `Aₙ`. -/
theorem rootEmbeddingA_transpose_mul (n : ℕ) :
    (rootEmbeddingA n)ᵀ * rootEmbeddingA n = CartanMatrix.A n := by
  ext j k
  simp only [Matrix.mul_apply, transpose_apply, rootEmbeddingA, of_apply, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- `rootEmbeddingA n` is injective on integer vectors: its `i`-th coordinate is
`y i - y (i - 1)`. -/
theorem rootEmbeddingA_injective (n : ℕ) :
    ∀ y : Fin n → ℤ, rootEmbeddingA n *ᵥ y = 0 → y = 0 := by
  intro y hy
  have hc : ∀ i : Fin (n + 1), (rootEmbeddingA n *ᵥ y) i =
      (if h : i.val < n then y ⟨i.val, h⟩ else 0) -
        (if h : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) := by
    intro i
    simp only [mulVec, dotProduct, rootEmbeddingA, of_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib]
    congr 1
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.val, h⟩] <;> simp [Fin.ext_iff]; omega
      · rw [Finset.sum_eq_zero]
        intro j _
        rw [ite_eq_right]
        intro e
        simp [Fin.ext_iff] at e
        omega
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩] <;> simp [Fin.ext_iff] <;> omega
      · rw [Finset.sum_eq_zero]
        intro j _
        rw [ite_eq_right]
        intro e
        simp [Fin.ext_iff] at e
        omega
  have key : ∀ m (h : m < n), y ⟨m, h⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro h
      have := congrFun hy ⟨0, by omega⟩
      rw [hc] at this
      simpa [h] using this
    | succ m ih =>
      intro h
      have := congrFun hy ⟨m + 1, by omega⟩
      rw [hc] at this
      simp only [h, dite_true, show 0 < m + 1 from by omega, Nat.add_sub_cancel,
        Pi.zero_apply] at this
      rw [ih (by omega), sub_zero] at this
      exact this
  funext k
  exact key k.val k.isLt

/-- **The root lattice `Aₙ`**, of rank `n`: the sublattice of `I_{n+1}` spanned by the
`e_j - e_{j+1}`. -/
def rootLatticeA (n : ℕ) : GramLattice (Fin n) :=
  (standardLattice (n + 1)).ofPullback (rootEmbeddingA n) (rootEmbeddingA_injective n)

/-- The Gram matrix of `Aₙ` is the Cartan matrix of type `Aₙ`. -/
theorem rootLatticeA_gram (n : ℕ) : (rootLatticeA n).gram = CartanMatrix.A n := by
  rw [rootLatticeA, ofPullback_gram, ← rootEmbeddingA_transpose_mul]
  simp [standardLattice, diagonalLattice]

/-- `A₁ = ⟨2⟩`. -/
theorem rootLatticeA_eq_rootA1 : rootLatticeA 1 = rootA1 :=
  GramLattice.ext (by rw [rootLatticeA_gram]; decide)

/-- `A₂`, with Gram matrix `[[2, -1], [-1, 2]]`. -/
theorem rootLatticeA_eq_rootA2 : rootLatticeA 2 = rootA2 :=
  GramLattice.ext (by rw [rootLatticeA_gram]; decide)

/-- Kim–Kim–Oh's `[2, 1, 2, 1, 2]` is `A₃`: changing the sign of the middle basis vector turns its
Gram matrix into the Cartan matrix. -/
theorem bracket21212_isometric_rootLatticeA3 : bracket21212.Isometric (rootLatticeA 3) :=
  ⟨!![1, 0, 0; 0, -1, 0; 0, 0, 1], by rw [rootLatticeA_gram]; decide,
    !![1, 0, 0; 0, -1, 0; 0, 0, 1], by decide⟩

end KimKimOh
