import KimKimOh.GramLattice.Isometry
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A sublattice and its orthogonal complement

Let `L` represent `S` (Gram matrix `T`, determinant `t`) by `X`, and let `N` be the lattice
`{z | Xᵀ G z = 0}`. Every `y` decomposes as `t y = X (adj T · Xᵀ G y) + z` with `z ∈ N`.

* `exists_glue`: `L` contains `S ⊥ N` (through a matrix `W`), the ranks add up, and
  `t L ⊆ S ⊥ N`.
* `exists_split`: if `t = 1`, then `L ≅ S ⊥ N`. Special cases: a vector of norm 1 splits off
  (`⟨1⟩`), and so do `I_k` and `E₈`.
* `card_le_of_injective`: ranks.
-/

namespace KimKimOh

open Matrix

/-- An integer matrix injective on integer vectors has at least as many rows as columns. -/
theorem card_le_of_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix n m ℤ) (h : ∀ y : m → ℤ, A *ᵥ y = 0 → y = 0) :
    Fintype.card m ≤ Fintype.card n := by
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact h y (by simpa [Matrix.toLin'_apply] using hy)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using this

namespace GramLattice

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The columns of a representation are independent. -/
theorem injective_of_gram {μ : Type*} [Fintype μ] (L : GramLattice ι) (M : GramLattice μ)
    {X : Matrix ι μ ℤ} (hX : Xᵀ * L.gram * X = M.gram) :
    ∀ y : μ → ℤ, X *ᵥ y = 0 → y = 0 := by
  intro y hy
  have : M.quadraticForm y = L.quadraticForm (X *ᵥ y) := by
    simp only [quadraticForm, bilinearForm, ← hX, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
  rw [hy] at this
  exact (M.quadraticForm_eq_zero_iff).mp (by rw [this]; simp [quadraticForm, bilinearForm])

/-- **A sublattice and its complement.** If `L` represents `S`, then `L` contains `S ⊥ N`
through a matrix `W`, the ranks add up, and `det S · L ⊆ S ⊥ N`. -/
theorem exists_glue (L : GramLattice ι) (S : GramLattice κ) (h : L.Represents S) :
    ∃ (m : ℕ) (N : GramLattice (Fin m)) (W : Matrix ι (κ ⊕ Fin m) ℤ),
      Wᵀ * L.gram * W = (S.orthogonalSum N).gram ∧ Fintype.card κ + m = Fintype.card ι ∧
      (∃ Z : Matrix (κ ⊕ Fin m) ι ℤ, W * Z = S.gram.det • (1 : Matrix ι ι ℤ)) ∧
      ∀ y : ι → ℤ, (∀ i, L.bilinearForm (fun a => W a (Sum.inl i)) y = 0) →
        ∃ c : Fin m → ℤ, y = W *ᵥ Sum.elim 0 c := by
  obtain ⟨X, hX⟩ := h
  set G := L.gram
  set T := S.gram
  set t := T.det with ht
  have ht0 : t ≠ 0 := (S.gram_det_pos).ne'
  have hTadj : T * T.adjugate = t • 1 := by rw [mul_adjugate]
  -- the complement
  let K : Submodule ℤ (ι → ℤ) := LinearMap.ker (Matrix.toLin' (Xᵀ * G))
  have hK : ∀ z, z ∈ K ↔ (Xᵀ * G) *ᵥ z = 0 := fun z => by
    simp [K, Matrix.toLin'_apply]
  obtain ⟨m, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) K
  let B : Matrix ι (Fin m) ℤ := Matrix.of fun a j => (b j : ι → ℤ) a
  have hBcol : ∀ j, (fun a => B a j) = (b j : ι → ℤ) := fun j => rfl
  have hBK : ∀ j, (Xᵀ * G) *ᵥ (b j : ι → ℤ) = 0 := fun j => (hK _).mp (b j).2
  have hBmul : ∀ c : Fin m → ℤ, B *ᵥ c = ((∑ j, c j • b j : K) : ι → ℤ) := by
    intro c
    funext a
    simp [B, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hBinj : ∀ c : Fin m → ℤ, B *ᵥ c = 0 → c = 0 := by
    intro c hc
    rw [hBmul] at hc
    have h0 : (∑ j, c j • b j : K) = 0 := Subtype.ext (by simpa using hc)
    have := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at this
    funext j
    exact this c h0 j
  let N := L.ofPullback B hBinj
  let W : Matrix ι (κ ⊕ Fin m) ℤ :=
    Matrix.of fun a k => Sum.elim (fun i => X a i) (fun j => B a j) k
  have hW : Wᵀ * L.gram * W = (S.orthogonalSum N).gram := by
    have hXB : ∀ i j, L.bilinearForm (fun a => X a i) (fun a => B a j) = 0 := by
      intro i j
      have h1 := congrFun (hBK j) i
      rw [← hBcol j] at h1
      rw [← transpose_mul_mul_apply]
      simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.mul_assoc, Finset.sum_mul] using h1
    ext k k'
    rw [transpose_mul_mul_apply]
    rcases k with i | j <;> rcases k' with i' | j'
    · simp only [W, of_apply, Sum.elim_inl, orthogonalSum_gram, fromBlocks_apply₁₁]
      have := congrFun (congrFun hX i) i'
      rw [transpose_mul_mul_apply] at this
      exact this
    · simp only [W, of_apply, Sum.elim_inl, Sum.elim_inr, orthogonalSum_gram, fromBlocks_apply₁₂]
      exact hXB i j'
    · simp only [W, of_apply, Sum.elim_inl, Sum.elim_inr, orthogonalSum_gram, fromBlocks_apply₂₁]
      rw [bilinearForm_comm]
      exact hXB i' j
    · simp only [W, of_apply, Sum.elim_inr, orthogonalSum_gram, fromBlocks_apply₂₂]
      show _ = (Bᵀ * L.gram * B) j j'
      rw [transpose_mul_mul_apply]
  -- decomposition of `t y`
  have hdec : ∀ y : ι → ℤ, ∃ (a : κ → ℤ) (c : Fin m → ℤ), t • y = X *ᵥ a + B *ᵥ c := by
    intro y
    set a := T.adjugate *ᵥ ((Xᵀ * G) *ᵥ y)
    have hz : t • y - X *ᵥ a ∈ K := by
      have hXGX : Xᵀ * G * X = T := hX
      rw [hK, mulVec_sub, mulVec_mulVec, hXGX, mulVec_smul]
      simp only [a, mulVec_mulVec, ← Matrix.mul_assoc, hTadj, Matrix.smul_mul, Matrix.one_mul,
        smul_mulVec, sub_self]
    refine ⟨a, b.repr ⟨_, hz⟩, ?_⟩
    rw [hBmul, b.sum_repr ⟨_, hz⟩]
    simp
  choose a c hac using hdec
  let Z : Matrix (κ ⊕ Fin m) ι ℤ :=
    Matrix.of fun k i => Sum.elim (fun i' => a (Pi.single i 1) i') (fun j => c (Pi.single i 1) j) k
  have hWZ : W * Z = t • (1 : Matrix ι ι ℤ) := by
    ext i i'
    have := congrFun (hac (Pi.single i' 1)) i
    simp only [W, Z, Matrix.mul_apply, of_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply] at this
    rw [← this, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]
  refine ⟨m, N, W, hW, ?_, ⟨Z, hWZ⟩, ?_⟩
  rotate_left
  · -- the complement
    intro y hy
    have hyK : y ∈ K := by
      rw [hK]
      funext i
      have e : ((Xᵀ * G) *ᵥ y) i = L.bilinearForm (fun a => W a (Sum.inl i)) y := by
        rw [← mulVec_mulVec]
        simp only [bilinearForm, W, of_apply, Sum.elim_inl]
        simp only [mulVec, dotProduct, transpose_apply]
        rfl
      rw [Pi.zero_apply, e, hy i]
    refine ⟨b.repr ⟨y, hyK⟩, ?_⟩
    have hsum := b.sum_repr ⟨y, hyK⟩
    have : W *ᵥ Sum.elim 0 (b.repr ⟨y, hyK⟩) = B *ᵥ (b.repr ⟨y, hyK⟩) := by
      funext a
      simp [W, mulVec, dotProduct, Fintype.sum_sum_type]
    rw [this, hBmul, hsum]
  -- the ranks
  have h1 := card_le_of_injective W (L.injective_of_gram (S.orthogonalSum N) hW)
  have h2 : Fintype.card ι ≤ Fintype.card (κ ⊕ Fin m) := by
    refine card_le_of_injective Z fun y hy => ?_
    have := congrArg (fun v => W *ᵥ v) hy
    simp only [mulVec_mulVec, hWZ, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.mp this).resolve_left ht0
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
  omega

/-- **Splitting.** A lattice representing a lattice of determinant one splits it off. -/
theorem exists_split (L : GramLattice ι) (S : GramLattice κ) (hS : S.gram.det = 1)
    (h : L.Represents S) :
    ∃ (m : ℕ) (N : GramLattice (Fin m)), Fintype.card κ + m = Fintype.card ι ∧
      L.Isometric (S.orthogonalSum N) := by
  obtain ⟨m, N, W, hW, hcard, ⟨Z, hWZ⟩, -⟩ := L.exists_glue S h
  rw [hS, one_smul] at hWZ
  exact ⟨m, N, hcard, W, hW, Z, hWZ⟩

omit [DecidableEq κ] in
/-- A representation whose columns span `L` is an isometry. -/
theorem isometric_of_span (L : GramLattice ι) (M : GramLattice κ) (W : Matrix ι κ ℤ)
    (hW : Wᵀ * L.gram * W = M.gram) (hspan : ∀ y : ι → ℤ, ∃ z, y = W *ᵥ z) :
    L.Isometric M := by
  choose z hz using hspan
  refine ⟨W, hW, Matrix.of fun k i => z (Pi.single i 1) k, ?_⟩
  ext i i'
  have := congrFun (hz (Pi.single i' 1)) i
  simp only [Matrix.mul_apply, of_apply]
  simp only [mulVec, dotProduct] at this
  rw [← this, Matrix.one_apply, Pi.single_apply]

end GramLattice

end KimKimOh
