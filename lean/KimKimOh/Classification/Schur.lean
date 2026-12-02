import KimKimOh.Classification.Indecomp

/-!
# Projections onto a sublattice (Bessel's inequality in integers)

Let `X` represent `R = Xᵀ G X` in `L`, with `d = det R > 0` and `A = adj R`. For a vector `v` of
`L` let `w = Xᵀ G v` be its pairings with the columns of `X`, and put

  `D(v) = d · Q(v) - wᵀ A w`.

Rationally, `wᵀ A w / d` is the norm of the projection of `v` onto the span of `X`, and `D(v) / d`
the norm of the orthogonal part. In integers:

* `quadraticForm_schurVector`: `z = d v - X A w` is a vector of `L` with `Q(z) = d · D(v)`; hence
  `D(v) ≥ 0` (`schurD_nonneg`).
* `schurD_combination`: `D(X a + t y) = t² D(y)`, and `pairV_combination`:
  `w(X a + t y) = R a + t w(y)`.
* `schurD_pos`: if every vector of `L` is `X a + t y`, then `D(y) > 0`.

With `d · Q(v) = wᵀ A w + D(v)` this pins down the norms of a lattice spanned by a sublattice and
one more vector.

* `det_eq_sq_mul_of_represents`: a representation between lattices of the same rank multiplies
  the determinant by a square.
* `quadraticForm_sum_smul`: the norm of a combination of vectors, through their Gram matrix.
-/

namespace KimKimOh

open Matrix GramLattice

variable {ι : Type*} [Fintype ι]

/-- The pairings of `v` with the columns of `X`. -/
def pairV (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) (v : ι → ℤ) : Fin k → ℤ :=
  Xᵀ *ᵥ (L.gram *ᵥ v)

theorem pairV_apply (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) (v : ι → ℤ) (i : Fin k) :
    pairV L X v i = L.bilinearForm (fun a => X a i) v :=
  rfl

theorem pairV_combination (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ)
    (a : Fin k → ℤ) (t : ℤ)
    (y : ι → ℤ) : pairV L X (X *ᵥ a + t • y) = (Xᵀ * L.gram * X) *ᵥ a + t • pairV L X y := by
  simp only [pairV, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]

/-- `D(v) = d Q(v) - wᵀ A w`. -/
def schurD (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) (v : ι → ℤ) : ℤ :=
  (Xᵀ * L.gram * X).det * L.quadraticForm v -
    pairV L X v ⬝ᵥ ((Xᵀ * L.gram * X).adjugate *ᵥ pairV L X v)

/-- The orthogonal part of `v`, scaled by `d`: `z = d v - X A w`. -/
def schurVector (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) (v : ι → ℤ) : ι → ℤ :=
  (Xᵀ * L.gram * X).det • v - X *ᵥ ((Xᵀ * L.gram * X).adjugate *ᵥ pairV L X v)

theorem isSymm_gram_pullback (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) :
    (Xᵀ * L.gram * X)ᵀ = Xᵀ * L.gram * X := by
  rw [transpose_mul, transpose_mul, transpose_transpose, L.gram_isSymm.eq, Matrix.mul_assoc]

theorem bilinearForm_mulVec_left (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ)
    (u : Fin k → ℤ)
    (v : ι → ℤ) : L.bilinearForm (X *ᵥ u) v = u ⬝ᵥ pairV L X v := by
  simp only [bilinearForm, pairV, mulVec_transpose]
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

theorem quadraticForm_mulVec (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) (u : Fin k → ℤ) :
    L.quadraticForm (X *ᵥ u) = u ⬝ᵥ ((Xᵀ * L.gram * X) *ᵥ u) := by
  rw [quadraticForm, bilinearForm_mulVec_left, pairV, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]

/-- **`Q(z) = d · D(v)`.** -/
theorem quadraticForm_schurVector (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) (v : ι → ℤ) :
    L.quadraticForm (schurVector L X v) = (Xᵀ * L.gram * X).det * schurD L X v := by
  set R := Xᵀ * L.gram * X with hR
  set w := pairV L X v
  set u := R.adjugate *ᵥ w
  have hsymm : Rᵀ = R := isSymm_gram_pullback L X
  have hadj : R.adjugateᵀ = R.adjugate := by rw [adjugate_transpose, hsymm]
  -- `u ⬝ w = w ⬝ A w` and `uᵀ R u = d · (w ⬝ A w)`
  have h1 : u ⬝ᵥ w = w ⬝ᵥ (R.adjugate *ᵥ w) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hadj]
  have h2 : u ⬝ᵥ (R *ᵥ u) = R.det * (w ⬝ᵥ (R.adjugate *ᵥ w)) := by
    rw [show R *ᵥ u = R.det • w by
      simp only [u, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec], dotProduct_smul, h1,
      smul_eq_mul]
  have hq : L.quadraticForm (schurVector L X v) =
      R.det * R.det * L.quadraticForm v - 2 * R.det * (u ⬝ᵥ w) +
      u ⬝ᵥ (R *ᵥ u) := by
    have e1 : L.quadraticForm (R.det • v - X *ᵥ u) =
        L.quadraticForm (R.det • v) + L.quadraticForm (X *ᵥ u) -
        2 * L.bilinearForm (R.det • v) (X *ᵥ u) := by
      simp only [quadraticForm, bilinearForm_sub_left, bilinearForm_sub_right,
          bilinearForm_comm L (X *ᵥ u) (R.det • v)]
      ring
    have e2 : L.quadraticForm (R.det • v) = R.det * R.det * L.quadraticForm v := by
      simp only [quadraticForm, bilinearForm_smul_left, bilinearForm_smul_right]
      ring
    have e3 : L.bilinearForm (R.det • v) (X *ᵥ u) = R.det * (u ⬝ᵥ w) := by
      rw [bilinearForm_smul_left, bilinearForm_comm, bilinearForm_mulVec_left]
    rw [schurVector, e1, e2, e3, quadraticForm_mulVec]
    ring
  rw [hq, h1, h2, schurD]
  ring

/-- **Bessel's inequality.** -/
theorem schurD_nonneg (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ)
    (hd : 0 < (Xᵀ * L.gram * X).det) (v : ι → ℤ) : 0 ≤ schurD L X v := by
  have := L.quadraticForm_nonneg (schurVector L X v)
  rw [quadraticForm_schurVector] at this
  by_contra h
  push Not at h
  nlinarith

theorem schurVector_combination (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ)
    (a : Fin k → ℤ) (t : ℤ)
    (y : ι → ℤ) : schurVector L X (X *ᵥ a + t • y) = t • schurVector L X y := by
  have hRa : (Xᵀ * L.gram * X).adjugate *ᵥ ((Xᵀ * L.gram * X) *ᵥ a) =
      (Xᵀ * L.gram * X).det • a := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  simp only [schurVector, pairV_combination, mulVec_add, mulVec_smul, hRa, smul_add, smul_sub]
  rw [smul_comm (Xᵀ * L.gram * X).det t y]
  abel

/-- **`D(X a + t y) = t² D(y)`.** -/
theorem schurD_combination (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ)
    (hd : 0 < (Xᵀ * L.gram * X).det) (a : Fin k → ℤ) (t : ℤ) (y : ι → ℤ) :
    schurD L X (X *ᵥ a + t • y) = t ^ 2 * schurD L X y := by
  have h1 := quadraticForm_schurVector L X (X *ᵥ a + t • y)
  rw [schurVector_combination, quadraticForm, bilinearForm_smul_left, bilinearForm_smul_right,
      ← quadraticForm, quadraticForm_schurVector] at h1
  have : (Xᵀ * L.gram * X).det * (schurD L X (X *ᵥ a + t • y) - t ^ 2 * schurD L X y) = 0 := by
    rw [mul_sub, ← h1]
    ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hd.ne'
  · linarith

/-- `d · Q(v) = wᵀ A w + D(v)`. -/
theorem det_mul_quadraticForm (L : GramLattice ι) {k : ℕ} (X : Matrix ι (Fin k) ℤ) (v : ι → ℤ) :
    (Xᵀ * L.gram * X).det * L.quadraticForm v =
      pairV L X v ⬝ᵥ ((Xᵀ * L.gram * X).adjugate *ᵥ pairV L X v) + schurD L X v := by
  rw [schurD]
  ring

/-- **The orthogonal part of the extra basis vector is nonzero.** -/
theorem schurD_pos {k : ℕ} (L : GramLattice (Fin (k + 1))) (X : Matrix (Fin (k + 1)) (Fin k) ℤ)
    (hd : 0 < (Xᵀ * L.gram * X).det) (y : Fin (k + 1) → ℤ)
    (hspan : ∀ v, ∃ (a : Fin k → ℤ) (t : ℤ), v = X *ᵥ a + t • y) : 0 < schurD L X y := by
  rcases (schurD_nonneg L X hd y).lt_or_eq with h | h
  · exact h
  exfalso
  set d := (Xᵀ * L.gram * X).det
  -- `d y` lies in the span of `X`, hence so does `d v` for every `v`
  have hz : schurVector L X y = 0 := by
    have := quadraticForm_schurVector L X y
    rw [← h, mul_zero] at this
    exact (L.quadraticForm_eq_zero_iff).mp this
  set u₀ := (Xᵀ * L.gram * X).adjugate *ᵥ pairV L X y
  have hy : d • y = X *ᵥ u₀ := sub_eq_zero.mp hz
  choose a t ha using hspan
  set Y : Matrix (Fin k) (Fin (k + 1)) ℤ := Matrix.of fun j i => d * a (Pi.single i 1) j +
    t (Pi.single i 1) * u₀ j
  have hXY : ∀ v, X *ᵥ (Y *ᵥ v) = d • v := by
    intro v
    have hcol : ∀ i, X *ᵥ (fun j => Y j i) = d • (Pi.single i 1 : Fin (k + 1) → ℤ) := by
      intro i
      have e := ha (Pi.single i 1)
      have : (fun j => Y j i) = d • a (Pi.single i 1) + t (Pi.single i 1) • u₀ := by
        funext j
        simp [Y]
      rw [this, mulVec_add, mulVec_smul, mulVec_smul, ← hy, smul_comm, ← smul_add, ← e]
    have hv : Y *ᵥ v = ∑ i, v i • (fun j => Y j i) := by
      funext j
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hv, mulVec_sum]
    simp only [mulVec_smul, hcol]
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  have hinj : ∀ v, Y *ᵥ v = 0 → v = 0 := by
    intro v hv
    have := hXY v
    rw [hv, mulVec_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hd.ne'
  have := card_le_of_injective Y hinj
  simp at this

/-! ### Determinants and norms of combinations -/

/-- A representation between lattices of the same rank multiplies the determinant by a square. -/
theorem det_eq_sq_mul_of_represents {n : ℕ} {L S : GramLattice (Fin n)} (h : L.Represents S) :
    ∃ c : ℤ, S.gram.det = c ^ 2 * L.gram.det := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X.det, by rw [← hX, det_mul, det_mul, det_transpose]; ring⟩

/-- The norm of `∑ cᵢ xᵢ` is `cᵀ H c` for the Gram matrix `H` of the `xᵢ`. -/
theorem bilinearForm_sum_left (L : GramLattice ι) {s : ℕ} (f : Fin s → ι → ℤ) (v : ι → ℤ) :
    L.bilinearForm (∑ i, f i) v = ∑ i, L.bilinearForm (f i) v := by
  simp [bilinearForm, sum_dotProduct]

theorem bilinearForm_sum_right (L : GramLattice ι) {s : ℕ} (u : ι → ℤ) (f : Fin s → ι → ℤ) :
    L.bilinearForm u (∑ i, f i) = ∑ i, L.bilinearForm u (f i) := by
  simp [bilinearForm, mulVec_sum, dotProduct_sum]

theorem quadraticForm_sum_smul (L : GramLattice ι) {s : ℕ} (x : Fin s → ι → ℤ) (c : Fin s → ℤ) :
    L.quadraticForm (∑ i, c i • x i) = ∑ i, ∑ j, c i * c j * L.bilinearForm (x i) (x j) := by
  rw [quadraticForm, bilinearForm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bilinearForm_smul_left, bilinearForm_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bilinearForm_smul_right]
  ring

end KimKimOh
