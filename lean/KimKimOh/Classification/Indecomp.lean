import KimKimOh.Classification.Units
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Additive indecomposability (Oh, §1)

* `represents_indecomp`: let `T` be spanned by vectors of norm 2 whose pairing graph is connected (a
  root lattice of type `A`, `D`, `E`, with its simple roots). If `I_k ⊥ L'` represents `T` and `L'`
  has no vector of norm one, then `I_k` or `L'` represents `T`. Each basis vector of `T` has norm
  `2 = Q(a) + Q'(b)` with `Q'(b) ≠ 1`, so it lies in one summand; a nonzero pairing keeps two basis
  vectors in the same summand.
* `card_le_of_represents`: a representation does not lower the rank.
* `isometric_of_represents`: a representation between lattices of the same rank is an isometry if
  the determinant of the source is squarefree (`det S = det(X)² det L`).
* `not_represents_standard_of_even`: no `I_k` represents a nonzero even lattice of determinant one
  (`I_k` would split it off, and it has no vector of norm one).
-/

namespace KimKimOh

open Matrix GramLattice

/-- The pairing graph of `G` (`i ~ j` when `G i j ≠ 0`) is connected. -/
def GraphConnected {t : ℕ} (G : Matrix (Fin t) (Fin t) ℤ) : Prop :=
  ∀ P : Fin t → Prop, (∃ i, P i) → (∀ i j, G i j ≠ 0 → P i → P j) → ∀ i, P i

/-- Connectivity from a spanning tree, given by parents `par` and depths `dep`. -/
theorem graphConnected_of_tree {t : ℕ} (G : Matrix (Fin t) (Fin t) ℤ) (r : Fin t)
    (par : Fin t → Fin t) (dep : Fin t → ℕ)
    (h : ∀ i, i ≠ r → G (par i) i ≠ 0 ∧ G i (par i) ≠ 0 ∧ dep (par i) < dep i) :
    GraphConnected G := by
  intro P ⟨i₀, hi₀⟩ hP
  -- every vertex is joined to the root
  have hr : ∀ n, ∀ i, dep i = n → (P i ↔ P r) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      by_cases hir : i = r
      · rw [hir]
      obtain ⟨he, he', hd⟩ := h i hir
      have := ih _ (hi ▸ hd) (par i) rfl
      exact ⟨fun hPi => this.mp (hP i (par i) he' hPi), fun hPr => hP (par i) i he (this.mpr hPr)⟩
  intro i
  exact (hr _ i rfl).mpr ((hr _ i₀ rfl).mp hi₀)

/-- **Additive indecomposability, componentwise.** For a family `(aᵢ, bᵢ)` in `I_k ⊥ L'` with the
connected Gram matrix `T` of norm-2 vectors, all `aᵢ = 0` or all `bᵢ = 0`. -/
theorem indecomp_sides {k m t : ℕ} (L' : GramLattice (Fin m)) (hL' : ∀ y, L'.quadraticForm y ≠ 1)
    {T : Matrix (Fin t) (Fin t) ℤ} (h2 : ∀ i, T i i = 2) (hconn : GraphConnected T)
    (a : Fin t → Fin k → ℤ) (b : Fin t → Fin m → ℤ)
    (hab : ∀ i j, (standardLattice k).bilinearForm (a i) (a j) +
        L'.bilinearForm (b i) (b j) = T i j) :
    (∀ i, a i = 0) ∨ (∀ i, b i = 0) := by
  -- each basis vector lies in one summand
  have hside : ∀ i, a i = 0 ∨ b i = 0 := by
    intro i
    have hi := hab i i
    rw [h2] at hi
    have h1 := (standardLattice k).quadraticForm_nonneg (a i)
    have h3 := L'.quadraticForm_nonneg (b i)
    have h4 := hL' (b i)
    change (standardLattice k).quadraticForm (a i) + L'.quadraticForm (b i) = 2 at hi
    rcases (show L'.quadraticForm (b i) = 0 ∨ L'.quadraticForm (b i) = 2 by omega) with h5 | h5
    · exact Or.inr ((L'.quadraticForm_eq_zero_iff).mp h5)
    · exact Or.inl (((standardLattice k).quadraticForm_eq_zero_iff).mp (by omega))
  -- a nonzero pairing keeps two basis vectors in the same summand
  have hprop : ∀ i j, T i j ≠ 0 → b i = 0 → b j = 0 := by
    intro i j hij hi
    rcases hside j with hj | hj
    · exfalso
      apply hij
      rw [← hab, hi, hj, bilinearForm_zero_left, bilinearForm_zero_right, add_zero]
    · exact hj
  by_cases hex : ∃ i, b i = 0
  · exact Or.inr (hconn _ hex hprop)
  · push Not at hex
    exact Or.inl fun i => (hside i).resolve_right (hex i)

/-- **Additive indecomposability.** -/
theorem represents_indecomp {k m t : ℕ} (L' : GramLattice (Fin m))
    (hL' : ∀ y, L'.quadraticForm y ≠ 1)
    (T : GramLattice (Fin t)) (h2 : ∀ i, T.gram i i = 2) (hconn : GraphConnected T.gram)
    (h : ((standardLattice k).orthogonalSum L').Represents T) :
    (standardLattice k).Represents T ∨ L'.Represents T := by
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨a, b, hab⟩ := h
  rcases indecomp_sides L' hL' h2 hconn a b hab with ha | hb
  · right
    rw [represents_iff_vectors]
    exact ⟨b, fun i j => by rw [← hab, ha i, ha j, bilinearForm_zero_left, zero_add]⟩
  · left
    rw [represents_iff_vectors]
    exact ⟨a, fun i j => by rw [← hab, hb i, hb j, bilinearForm_zero_left, add_zero]⟩

/-- A representation does not lower the rank. -/
theorem card_le_of_represents {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {L : GramLattice ι} {S : GramLattice κ} (h : L.Represents S) :
    Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨X, hX⟩ := h
  exact card_le_of_injective X (L.injective_of_gram S hX)

/-- A representation between lattices of the same rank is an isometry if the determinant of the
source is squarefree. -/
theorem isometric_of_represents {n : ℕ} {L S : GramLattice (Fin n)} (h : L.Represents S)
    (hS : Squarefree S.gram.det) : L.Isometric S := by
  obtain ⟨X, hX⟩ := h
  have hdet : S.gram.det = X.det * X.det * L.gram.det := by
    rw [← hX, det_mul, det_mul, det_transpose]
    ring
  have hu : IsUnit X.det := hS _ ⟨L.gram.det, by rw [hdet]⟩
  have hsq : X.det * X.det = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num
  refine ⟨X, hX, X.det • X.adjugate, ?_⟩
  rw [Matrix.mul_smul, mul_adjugate, smul_smul, hsq, one_smul]

/-- The determinant of a lattice with an `LDLᵀ` certificate whose `U` is unitriangular. -/
theorem det_of_ldl {n : ℕ} {L : GramLattice (Fin n)} {G : Matrix (Fin n) (Fin n) ℤ}
    {U V : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ} {hVU : V * U = 1}
    {hG : G.map (Int.cast : ℤ → ℚ) = Uᵀ * diagonal d * U} {hd : ∀ i, 0 < d i}
    (hL : L = ofLDL G U V d hVU hG hd) (hU : ∀ j i, j < i → U i j = 0) (hU1 : ∀ i, U i i = 1) :
    (L.gram.det : ℚ) = ∏ i, d i := by
  subst hL
  have hdetU : U.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j hij => hU j i hij)]
    simp [hU1]
  have : ((G.map (Int.cast : ℤ → ℚ)).det) = ∏ i, d i := by
    rw [hG, det_mul, det_mul, det_transpose, hdetU, det_diagonal]
    ring
  rw [← this]
  have e := RingHom.map_det (Int.castRingHom ℚ) G
  rw [eq_intCast, RingHom.mapMatrix_apply, Int.coe_castRingHom] at e
  exact e

/-! ### Even unimodular lattices -/

theorem quadraticForm_add {ι : Type*} [Fintype ι] (L : GramLattice ι) (u w : ι → ℤ) :
    L.quadraticForm (u + w) = L.quadraticForm u + L.quadraticForm w + 2 * L.bilinearForm u w := by
  simp only [quadraticForm, bilinearForm_add_left, bilinearForm_add_right, bilinearForm_comm L w u]
  ring

/-- A lattice with even diagonal is even. -/
theorem even_quadraticForm {ι : Type*} [Fintype ι] [DecidableEq ι] (L : GramLattice ι)
    (h : ∀ i, Even (L.gram i i)) (v : ι → ℤ) : Even (L.quadraticForm v) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [quadraticForm, bilinearForm]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, quadraticForm_add]
    have : L.quadraticForm (v a • Pi.single a 1) = v a * v a * L.gram a a := by
      simp only [quadraticForm, bilinearForm_smul_left, bilinearForm_smul_right]
      simp [bilinearForm, mulVec, dotProduct, Pi.single_apply]
      ring
    rw [this]
    exact (((h a).mul_left _).add ih).add (even_two_mul _)

/-- **No `I_k` represents a nonzero even lattice of determinant one.** -/
theorem not_represents_standard_of_even {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : GramLattice ι) (hS : S.gram.det = 1) (heven : ∀ i, Even (S.gram i i)) (i₀ : ι) :
    ¬ (standardLattice k).Represents S := by
  intro h
  obtain ⟨m, N, -, hiso⟩ := (standardLattice k).exists_split S hS h
  obtain ⟨Y, hY, X, hYX⟩ := hiso.symm
  -- the images of the unit vectors have no component in `S`
  have h0 : ∀ a i, Y (Sum.inl a) i = 0 := by
    intro a i
    have hi := congrFun (congrFun hY i) i
    rw [transpose_mul_mul_apply, ← quadraticForm, orthogonalSum_quadraticForm] at hi
    have h1 := S.quadraticForm_nonneg ((fun p => Y p i) ∘ Sum.inl)
    have h2 := N.quadraticForm_nonneg ((fun p => Y p i) ∘ Sum.inr)
    have h3 := even_quadraticForm S heven ((fun p => Y p i) ∘ Sum.inl)
    simp only [standardLattice, diagonalLattice, diagonal_apply_eq] at hi
    have h4 : S.quadraticForm ((fun p => Y p i) ∘ Sum.inl) = 0 := by
      rcases h3 with ⟨c, hc⟩
      omega
    have := congrFun ((S.quadraticForm_eq_zero_iff).mp h4) a
    simpa using this
  have := congrFun (congrFun hYX (Sum.inl i₀)) (Sum.inl i₀)
  simp [Matrix.mul_apply, h0] at this

/-- `L ⊥ M ≅ M ⊥ L`. -/
theorem isometric_orthogonalSum_comm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (L : GramLattice ι) (M : GramLattice κ) :
    (L.orthogonalSum M).Isometric (M.orthogonalSum L) := by
  refine isometric_of_submatrix _ _ (Equiv.sumComm κ ι) ?_
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

end KimKimOh
