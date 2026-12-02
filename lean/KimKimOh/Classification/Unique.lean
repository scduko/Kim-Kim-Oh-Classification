import KimKimOh.Classification.Exceptional
import KimKimOh.Classification.Candidates8

/-!
# Three uniqueness statements of Oh (2000)

* `isometric_E7` (Oh, §2): a lattice of rank 7 representing `E₆` and `A₆` is `E₇`.
* `isometric_E8` (Oh, Theorem 3.3): a lattice of rank 8 representing `E₇` and `D₇` is `E₈`.
* `isometric_E7g` (Oh, Theorem 3.3): a lattice of rank 8 with no vector of norm one representing
  `E₇` and `A₆77[2 1/7]` is `E₇6[1½]`.

Let `R = E₆` or `E₇` (`p = det R = 3, 2`, `A = adj R`). A basis of `R` extends to a basis `X, y` of
`L` (`exists_basis_ext`), and `p Q(X a + t y) = wᵀ A w + t² D` with `w = R a + t q`, `q` the
pairings of `y` and `D > 0` (`norm_combination`, `schurD_pos`). The values `wᵀ A w` lie in
`{0, 4, 6, …}` (`E₆`) or `{0, 3, 4, …}` (`E₇`), and `0` only for `w = 0`. So a root `X a + t y` with
`t ≠ 0` bounds `D`; for each value of `D`, either the roots with `t ≠ 0` are orthogonal to `R`, and
the connected diagram of the second lattice puts it inside `R` or orthogonal to `R`
(`types_connected`), which the determinants or the rank exclude; or the class of `q` gives a vector
`z` completing `R` to the target lattice (`represents_of_ext`), which has squarefree determinant
(`isometric_of_represents`).
-/

namespace KimKimOh

open Matrix GramLattice

set_option maxRecDepth 10000

/-! ### Generic lemmas -/

theorem bilinearForm_mulVec_mulVec {ι : Type*} [Fintype ι] (L : GramLattice ι) {k : ℕ}
    (X : Matrix ι (Fin k) ℤ) (u v : Fin k → ℤ) :
    L.bilinearForm (X *ᵥ u) (X *ᵥ v) = u ⬝ᵥ ((Xᵀ * L.gram * X) *ᵥ v) := by
  rw [bilinearForm_mulVec_left, pairV_mulVec]

/-- An integer square is `0`, `1`, `4` or at least `9`. -/
theorem sq_cases (t : ℤ) : t ^ 2 = 0 ∨ t ^ 2 = 1 ∨ t ^ 2 = 4 ∨ 9 ≤ t ^ 2 := by
  rcases (show -2 ≤ t ∧ t ≤ 2 ∨ t ≤ -3 ∨ 3 ≤ t by omega) with ⟨h1, h2⟩ | h | h
  · interval_cases t <;> norm_num
  · right; right; right; nlinarith
  · right; right; right; nlinarith

/-- `n` is not a square if it lies strictly between `m²` and `(m + 1)²`. -/
theorem sq_ne_of_between {c n m : ℤ} (hm : 0 ≤ m) (h1 : m ^ 2 < n) (h2 : n < (m + 1) ^ 2) :
    c ^ 2 ≠ n := by
  intro h
  rw [← sq_abs] at h
  rcases le_or_gt |c| m with h3 | h3
  · nlinarith [abs_nonneg c]
  · nlinarith [abs_nonneg c]

/-- A lattice spanned by `X` and one more vector `z` represents the lattice with the
corresponding Gram matrix. -/
theorem represents_of_ext {k : ℕ} {ι : Type*} [Fintype ι] (L : GramLattice ι)
    (X : Matrix ι (Fin k) ℤ) (z : ι → ℤ) (T : GramLattice (Fin (k + 1)))
    (h1 : T.gram.submatrix Fin.castSucc Fin.castSucc = Xᵀ * L.gram * X)
    (h2 : (fun i => T.gram (Fin.castSucc i) (Fin.last k)) = pairV L X z)
    (h3 : T.gram (Fin.last k) (Fin.last k) = L.quadraticForm z) : L.Represents T := by
  rw [represents_iff_vectors]
  refine ⟨Fin.lastCases z fun i a => X a i, fun i j => ?_⟩
  have hT : ∀ i j, T.gram i j = T.gram j i := fun i j => (T.gram_isSymm.apply i j).symm
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.lastCases_last]
    exact h3.symm
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [hT, bilinearForm_comm, ← pairV_apply, ← h2]
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [← pairV_apply, ← h2]
  · simp only [Fin.lastCases_castSucc]
    rw [← transpose_mul_mul_apply, ← h1]
    rfl

/-- **The type argument.** If every vector of a connected family is in the span of `X`
(`t = 0`) or orthogonal to it, then all are of one type. -/
theorem types_connected {k s : ℕ} {ι : Type*} [Fintype ι] (L : GramLattice ι)
    (X : Matrix ι (Fin k) ℤ) (y : ι → ℤ) (T : Matrix (Fin s) (Fin s) ℤ) (hconn : GraphConnected T)
    (x : Fin s → ι → ℤ) (hx : ∀ i j, L.bilinearForm (x i) (x j) = T i j) (a : Fin s → Fin k → ℤ)
    (t : Fin s → ℤ) (hat : ∀ i, x i = X *ᵥ a i + t i • y)
    (htype : ∀ i, t i ≠ 0 → pairV L X (x i) = 0) :
    (∀ i, t i = 0) ∨ (∀ i, pairV L X (x i) = 0) := by
  by_cases h : ∃ i, t i ≠ 0
  · right
    have hall := hconn (fun i => t i ≠ 0) h fun i j hij hi => by
      intro hj
      apply hij
      rw [← hx, bilinearForm_comm, hat j, hj, zero_smul, add_zero,
        bilinearForm_mulVec_left, htype i hi,
        dotProduct_zero]
    exact fun i => htype i (hall i)
  · left
    push Not at h
    exact h

/-- If a family lies in the span of `X`, the sublattice `R` represents it. -/
theorem represents_of_span {k s : ℕ} {ι : Type*} [Fintype ι] (L : GramLattice ι)
    (X : Matrix ι (Fin k) ℤ) (R : GramLattice (Fin k)) (hX : Xᵀ * L.gram * X = R.gram)
    (T : GramLattice (Fin s)) (x : Fin s → ι → ℤ)
        (hx : ∀ i j, L.bilinearForm (x i) (x j) = T.gram i j)
    (a : Fin s → Fin k → ℤ) (ha : ∀ i, x i = X *ᵥ a i) : R.Represents T := by
  rw [represents_iff_vectors]
  refine ⟨a, fun i j => ?_⟩
  rw [← hx, ha, ha, bilinearForm_mulVec_mulVec, hX]
  rfl

/-- If a family is orthogonal to `X`, the lattice represents `R ⊥ T`. -/
theorem represents_of_orthogonal {k s : ℕ} {ι : Type*} [Fintype ι] (L : GramLattice ι)
    (X : Matrix ι (Fin k) ℤ) (R : GramLattice (Fin k)) (hX : Xᵀ * L.gram * X = R.gram)
    (T : GramLattice (Fin s)) (x : Fin s → ι → ℤ)
        (hx : ∀ i j, L.bilinearForm (x i) (x j) = T.gram i j)
    (h0 : ∀ i, pairV L X (x i) = 0) : L.Represents (R.orthogonalSum T) := by
  rw [represents_iff_vectors]
  refine ⟨Sum.elim (fun i a => X a i) x, fun i j => ?_⟩
  rcases i with i | i <;> rcases j with j | j
  · simp only [Sum.elim_inl, orthogonalSum_gram, fromBlocks_apply₁₁]
    rw [← transpose_mul_mul_apply, hX]
  · simp only [Sum.elim_inl, Sum.elim_inr, orthogonalSum_gram, fromBlocks_apply₁₂,
      Matrix.zero_apply]
    rw [← pairV_apply, h0]
    rfl
  · simp only [Sum.elim_inl, Sum.elim_inr, orthogonalSum_gram, fromBlocks_apply₂₁,
      Matrix.zero_apply]
    rw [bilinearForm_comm, ← pairV_apply, h0]
    rfl
  · simp only [Sum.elim_inr, orthogonalSum_gram, fromBlocks_apply₂₂]
    exact hx i j

/-- The norm of `X a + t y`. -/
theorem norm_combination {ι : Type*} [Fintype ι] (L : GramLattice ι) {k : ℕ}
    (X : Matrix ι (Fin k) ℤ)
    (hd : 0 < (Xᵀ * L.gram * X).det) (a : Fin k → ℤ) (t : ℤ) (y : ι → ℤ) :
    (Xᵀ * L.gram * X).det * L.quadraticForm (X *ᵥ a + t • y) =
      pairV L X (X *ᵥ a + t • y) ⬝ᵥ ((Xᵀ * L.gram * X).adjugate *ᵥ pairV L X (X *ᵥ a + t • y)) +
        t ^ 2 * schurD L X y := by
  rw [det_mul_quadraticForm, schurD_combination L X hd]

/-! ### Determinants -/

theorem rootA6_det : rootA6.gram.det = 7 := by
  have h := det_of_ldl (L := rootA6) rfl (by decide +kernel) (by decide +kernel)
  norm_num [Fin.prod_univ_succ] at h
  exact_mod_cast h

theorem latticeD7_det : rootD7.gram.det = 4 := by
  have h := det_of_ldl (L := rootD7) rfl (by decide +kernel) (by decide +kernel)
  norm_num [Fin.prod_univ_succ] at h
  exact_mod_cast h

theorem latticeT7_det : latticeT7.gram.det = 11 := by
  have h := det_of_ldl (L := latticeT7) rfl (by decide +kernel) (by decide +kernel)
  norm_num [Fin.prod_univ_succ] at h
  exact_mod_cast h

theorem gluedE7_det : gluedE7.gram.det = 3 := by
  have h := det_of_ldl (L := gluedE7) rfl (by decide +kernel) (by decide +kernel)
  norm_num [Fin.prod_univ_succ] at h
  exact_mod_cast h

theorem rootA6_connected : GraphConnected rootA6.gram :=
  graphConnected_of_tree _ 0 ![0, 0, 1, 2, 3, 4] ![0, 1, 2, 3, 4, 5] (by decide +kernel)

theorem latticeD7_connected : GraphConnected rootD7.gram :=
  graphConnected_of_tree _ 0 ![0, 0, 1, 2, 3, 4, 1] ![0, 1, 2, 3, 4, 5, 2] (by decide +kernel)

/-! ### `E₇` -/

/-- **A lattice of rank 7 representing `E₆` and `A₆` is `E₇`.** -/
theorem isometric_E7 (L : GramLattice (Fin 7)) (hE : L.Represents rootE6)
    (hA : L.Represents rootA6) : L.Isometric rootE7 := by
  obtain ⟨X, y, hX, hspan⟩ := exists_basis_ext L rootE6 (by rw [rootE6_det]; exact Int.prime_three)
    (by rw [rootE6_det]; exact maxE6) hE
  have hd : (Xᵀ * L.gram * X).det = 3 := by rw [hX, rootE6_det]
  have hadj : (Xᵀ * L.gram * X).adjugate = adjE6 := by rw [hX, adjugate_rootE6]
  have hd0 : 0 < (Xᵀ * L.gram * X).det := by rw [hd]; norm_num
  set D := schurD L X y with hDdef
  have hD : 0 < D := schurD_pos L X hd0 y hspan
  set q := pairV L X y
  have hpair : ∀ a t, pairV L X (X *ᵥ a + t • y) = rootE6.gram *ᵥ a + t • q := fun a t => by
    rw [pairV_combination, hX]
  have hnorm : ∀ a t, 3 * L.quadraticForm (X *ᵥ a + t • y) =
      (rootE6.gram *ᵥ a + t • q) ⬝ᵥ (adjE6 *ᵥ (rootE6.gram *ᵥ a + t • q)) + t ^ 2 * D := by
    intro a t
    rw [← hd, norm_combination L X hd0, hpair, hadj]
  have hval : ∀ w : Fin 6 → ℤ, 0 ≤ w ⬝ᵥ (adjE6 *ᵥ w) ∧
      (w ⬝ᵥ (adjE6 *ᵥ w) % 6 = 0 ∨ w ⬝ᵥ (adjE6 *ᵥ w) % 6 = 4) := by
    intro w
    refine ⟨adjugateE6_nonneg w, ?_⟩
    rcases val6_cases w with ⟨b, -, hb⟩ | h4
    · obtain ⟨m, hm⟩ := rootE6_even b
      left; omega
    · right; exact h4
  -- the copy of `A₆`
  rw [represents_iff_vectors] at hA
  obtain ⟨x, hx⟩ := hA
  choose a t hat using fun i => hspan (x i)
  have hdiag : ∀ i, rootA6.gram i i = 2 := by decide +kernel
  have hroot : ∀ i, 6 = (pairV L X (x i)) ⬝ᵥ (adjE6 *ᵥ pairV L X (x i)) + t i ^ 2 * D := by
    intro i
    have h2 : L.quadraticForm (x i) = 2 := by rw [quadraticForm, hx, hdiag]
    rw [hat, hpair, ← hnorm, ← hat, h2]
    norm_num
  -- not all of `A₆` is in `E₆`
  have hnot : ∃ i, t i ≠ 0 := by
    by_contra h
    push Not at h
    have := represents_of_span L X rootE6 hX rootA6 x hx a fun i => by rw [hat, h, zero_smul,
      add_zero]
    obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents this
    rw [rootA6_det, rootE6_det] at hc
    omega
  obtain ⟨i₀, hi₀⟩ := hnot
  -- hence `D = 2` or `D = 6`
  have hD26 : D = 2 ∨ D = 6 := by
    have h := hroot i₀
    obtain ⟨h0, h46⟩ := hval (pairV L X (x i₀))
    rcases sq_cases (t i₀) with h1 | h1 | h1 | h1
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) hi₀
    · rw [h1] at h; omega
    · rw [h1] at h; omega
    · nlinarith
  rcases hD26 with hD2 | hD6
  · -- `D = 2`: the class of `q` gives the missing root of `E₇`
    obtain ⟨r, b, hr0, hr3, hq⟩ := exists_class rootE6.gram classB6 classC6 5 classE6
      (show (0 : ℤ) < 3 by norm_num) (adjE6 *ᵥ Pi.single 5 1)
      (by rw [mulVec_mulVec, mul_adjugateE6, smul_mulVec, one_mulVec]) q
    have hDq : D = 3 * L.quadraticForm y - q ⬝ᵥ (adjE6 *ᵥ q) := by rw [hDdef, schurD, hd, hadj]
    have hvq := val_class rootE6.gram adjE6 3 adjugateE6_mul adjugateE6_symm 5 b r
    rw [← hq] at hvq
    have hA55 : adjE6 5 5 = 4 := by decide +kernel
    obtain ⟨m, hm⟩ := rootE6_even b
    have hr : r = 1 ∨ r = 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h | h | h
      · exfalso
        rw [h] at hvq
        omega
      · exact Or.inl h
      · exact Or.inr h
    -- `z = X a + t y` with pairings `-e₅`
    obtain ⟨az, tz, htz, hpz⟩ : ∃ (az : Fin 6 → ℤ) (tz : ℤ), tz ^ 2 = 1 ∧
        pairV L X (X *ᵥ az + tz • y) = -Pi.single 5 1 := by
      rcases hr with rfl | rfl
      · refine ⟨b, -1, by norm_num, ?_⟩
        rw [hpair, hq]
        simp only [one_smul, neg_smul, smul_add]
        abel
      · refine ⟨-b - adjE6 *ᵥ Pi.single 5 1, 1, by norm_num, ?_⟩
        rw [hpair, hq, mulVec_sub, mulVec_neg, mulVec_mulVec, mul_adjugateE6, smul_mulVec,
          one_mulVec, one_smul]
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
    set z := X *ᵥ az + tz • y
    have hz2 : L.quadraticForm z = 2 := by
      have h : 3 * L.quadraticForm z = _ := hnorm az tz
      rw [← hpair, hpz, htz, hD2] at h
      have : (-Pi.single (5 : Fin 6) (1 : ℤ)) ⬝ᵥ (adjE6 *ᵥ -Pi.single 5 1) = 4 := by
        decide +kernel
      rw [this] at h
      omega
    have hrep : L.Represents rootE7 := by
      refine represents_of_ext L X z rootE7 ?_ ?_ ?_
      · rw [hX]; decide +kernel
      · rw [hpz]; decide +kernel
      · rw [hz2]; decide +kernel
    exact isometric_of_represents hrep (by rw [rootE7_det]; exact Int.prime_two.squarefree)
  · -- `D = 6`: the roots off `E₆` are orthogonal to it
    exfalso
    have htype : ∀ i, t i ≠ 0 → pairV L X (x i) = 0 := by
      intro i hi
      have h := hroot i
      obtain ⟨h0, -⟩ := hval (pairV L X (x i))
      rw [hD6] at h
      have ht : 1 ≤ t i ^ 2 := by
        rcases sq_cases (t i) with h1 | h1 | h1 | h1
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) hi
        all_goals omega
      exact val6_eq_zero (by nlinarith)
    rcases types_connected L X y rootA6.gram rootA6_connected x hx a t hat htype with h | h
    · exact hi₀ (h i₀)
    · have := card_le_of_represents (represents_of_orthogonal L X rootE6 hX rootA6 x hx h)
      simp at this

/-! ### `E₈` and `E₇6[1½]` -/

/-- The setting for `R = E₇` in a lattice of rank 8: a basis `X, y` and the norms of `X a + t y`. -/
theorem e7_setting (L : GramLattice (Fin 8)) (hE : L.Represents rootE7) :
    ∃ (X : Matrix (Fin 8) (Fin 7) ℤ) (y : Fin 8 → ℤ) (D : ℤ), Xᵀ * L.gram * X = rootE7.gram ∧
      (∀ v, ∃ (a : Fin 7 → ℤ) (t : ℤ), v = X *ᵥ a + t • y) ∧ 0 < D ∧
      (∀ (a : Fin 7 → ℤ) (t : ℤ), pairV L X (X *ᵥ a + t • y) = rootE7.gram *ᵥ a + t • pairV L X y) ∧
      (∀ (a : Fin 7 → ℤ) (t : ℤ), 2 * L.quadraticForm (X *ᵥ a + t • y) =
        (rootE7.gram *ᵥ a + t • pairV L X y) ⬝ᵥ
        (adjE7 *ᵥ (rootE7.gram *ᵥ a + t • pairV L X y)) + t ^ 2 * D) ∧
      D = 2 * L.quadraticForm y - pairV L X y ⬝ᵥ (adjE7 *ᵥ pairV L X y) := by
  obtain ⟨X, y, hX, hspan⟩ := exists_basis_ext L rootE7 (by rw [rootE7_det]; exact Int.prime_two)
    (by rw [rootE7_det]; exact maxE7) hE
  have hd : (Xᵀ * L.gram * X).det = 2 := by rw [hX, rootE7_det]
  have hadj : (Xᵀ * L.gram * X).adjugate = adjE7 := by rw [hX, adjugate_rootE7]
  have hd0 : 0 < (Xᵀ * L.gram * X).det := by rw [hd]; norm_num
  have hpair : ∀ a t, pairV L X (X *ᵥ a + t • y) = rootE7.gram *ᵥ a + t • pairV L X y :=
    fun a t => by rw [pairV_combination, hX]
  refine ⟨X, y, schurD L X y, hX, hspan, schurD_pos L X hd0 y hspan, hpair, fun a t => ?_, ?_⟩
  · rw [← hd, norm_combination L X hd0, hpair, hadj]
  · rw [schurD, hd, hadj]

theorem val7_facts (w : Fin 7 → ℤ) : 0 ≤ w ⬝ᵥ (adjE7 *ᵥ w) ∧
    (w ⬝ᵥ (adjE7 *ᵥ w) % 4 = 0 ∨ w ⬝ᵥ (adjE7 *ᵥ w) % 4 = 3) := by
  refine ⟨adjugateE7_nonneg w, ?_⟩
  rcases val7_cases w with ⟨b, -, hb⟩ | ⟨b, -, h3⟩
  · obtain ⟨m, hm⟩ := rootE7_even b
    left; omega
  · right; exact h3

/-- The class of the pairings `q` of `y`, and `D` modulo 2. -/
theorem e7_class (q : Fin 7 → ℤ) : ∃ (r : ℤ) (b : Fin 7 → ℤ) (m : ℤ), (r = 0 ∨ r = 1) ∧
    q = r • Pi.single 6 1 + rootE7.gram *ᵥ b ∧
    q ⬝ᵥ (adjE7 *ᵥ q) = r ^ 2 * 3 + 4 * r * b 6 + 4 * m := by
  obtain ⟨r, b, hr0, hr2, hq⟩ := exists_class rootE7.gram classB7 classC7 6 classE7
    (show (0 : ℤ) < 2 by norm_num) (adjE7 *ᵥ Pi.single 6 1)
    (by rw [mulVec_mulVec, mul_adjugateE7, smul_mulVec, one_mulVec]) q
  obtain ⟨m, hm⟩ := rootE7_even b
  refine ⟨r, b, m, by omega, hq, ?_⟩
  rw [hq, val_class rootE7.gram adjE7 2 adjugateE7_mul adjugateE7_symm 6 b r,
    show adjE7 6 6 = 3 by decide +kernel, hm]
  ring

/-- **A lattice of rank 8 representing `E₇` and `D₇` is `E₈`.** -/
theorem isometric_E8 (L : GramLattice (Fin 8)) (hE : L.Represents rootE7)
    (hD7 : L.Represents rootD7) : L.Isometric rootE8 := by
  obtain ⟨X, y, D, hX, hspan, hD, hpair, hnorm, hDq⟩ := e7_setting L hE
  set q := pairV L X y
  rw [represents_iff_vectors] at hD7
  obtain ⟨x, hx⟩ := hD7
  choose a t hat using fun i => hspan (x i)
  have hdiag : ∀ i, rootD7.gram i i = 2 := by decide +kernel
  have hroot : ∀ i, 4 = (pairV L X (x i)) ⬝ᵥ (adjE7 *ᵥ pairV L X (x i)) + t i ^ 2 * D := by
    intro i
    have h2 : L.quadraticForm (x i) = 2 := by rw [quadraticForm, hx, hdiag]
    rw [hat, hpair, ← hnorm, ← hat, h2]
    norm_num
  have hnot : ∃ i, t i ≠ 0 := by
    by_contra h
    push Not at h
    have := represents_of_span L X rootE7 hX rootD7 x hx a fun i => by rw [hat, h, zero_smul,
      add_zero]
    obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents this
    rw [latticeD7_det, rootE7_det] at hc
    exact sq_ne_of_between (c := c) (n := 2) (m := 1) (by norm_num) (by norm_num)
        (by norm_num) (by omega)
  obtain ⟨i₀, hi₀⟩ := hnot
  have hD14 : D = 1 ∨ D = 4 := by
    have h := hroot i₀
    obtain ⟨h0, h03⟩ := val7_facts (pairV L X (x i₀))
    rcases sq_cases (t i₀) with h1 | h1 | h1 | h1
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) hi₀
    · rw [h1] at h; omega
    · rw [h1] at h; omega
    · nlinarith
  rcases hD14 with hD1 | hD4
  · obtain ⟨r, b, m, hr, hq, hvq⟩ := e7_class q
    rcases hr with rfl | rfl
    · exfalso
      rw [hvq] at hDq
      omega
    · obtain ⟨az, tz, htz, hpz⟩ : ∃ (az : Fin 7 → ℤ) (tz : ℤ), tz ^ 2 = 1 ∧
          pairV L X (X *ᵥ az + tz • y) = -Pi.single 6 1 := by
        refine ⟨b, -1, by norm_num, ?_⟩
        rw [hpair, hq]
        simp only [one_smul, neg_smul, smul_add]
        abel
      set z := X *ᵥ az + tz • y
      have hz2 : L.quadraticForm z = 2 := by
        have h : 2 * L.quadraticForm z = _ := hnorm az tz
        rw [← hpair, hpz, htz, hD1] at h
        have : (-Pi.single (6 : Fin 7) (1 : ℤ)) ⬝ᵥ (adjE7 *ᵥ -Pi.single 6 1) = 3 := by
          decide +kernel
        rw [this] at h
        omega
      have hrep : L.Represents rootE8 := by
        refine represents_of_ext L X z rootE8 ?_ ?_ ?_
        · rw [hX]; decide +kernel
        · rw [hpz]; decide +kernel
        · rw [hz2]; decide +kernel
      exact isometric_of_represents hrep (by rw [rootE8_det]; exact squarefree_one)
  · exfalso
    have htype : ∀ i, t i ≠ 0 → pairV L X (x i) = 0 := by
      intro i hi
      have h := hroot i
      obtain ⟨h0, -⟩ := val7_facts (pairV L X (x i))
      rw [hD4] at h
      have ht : 1 ≤ t i ^ 2 := by
        rcases sq_cases (t i) with h1 | h1 | h1 | h1
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) hi
        all_goals omega
      exact val7_eq_zero (by nlinarith)
    rcases types_connected L X y rootD7.gram latticeD7_connected x hx a t hat htype with h | h
    · exact hi₀ (h i₀)
    · have := card_le_of_represents (represents_of_orthogonal L X rootE7 hX rootD7 x hx h)
      simp at this

/-- **A lattice of rank 8 with no vector of norm one representing `E₇` and `A₆77[2 1/7]` is
`E₇6[1½]`.** -/
theorem isometric_E7g (L : GramLattice (Fin 8)) (hL : ∀ v, L.quadraticForm v ≠ 1)
    (hE : L.Represents rootE7) (hT : L.Represents latticeT7) : L.Isometric gluedE7 := by
  obtain ⟨X, y, D, hX, hspan, hD, hpair, hnorm, hDq⟩ := e7_setting L hE
  set q := pairV L X y
  rw [represents_iff_vectors] at hT
  obtain ⟨x, hx⟩ := hT
  choose a t hat using fun i => hspan (x i)
  have hsub : latticeT7.gram.submatrix Fin.castSucc Fin.castSucc = rootA6.gram := by decide +kernel
  have hxA : ∀ i j, L.bilinearForm (x (Fin.castSucc i)) (x (Fin.castSucc j)) = rootA6.gram i j := by
    intro i j
    rw [hx, ← hsub]
    rfl
  have hdiag : ∀ i, rootA6.gram i i = 2 := by decide +kernel
  have hrootA : ∀ i, 4 = (pairV L X (x (Fin.castSucc i))) ⬝ᵥ
      (adjE7 *ᵥ pairV L X (x (Fin.castSucc i))) + t (Fin.castSucc i) ^ 2 * D := by
    intro i
    have h2 : L.quadraticForm (x (Fin.castSucc i)) = 2 := by rw [quadraticForm, hxA, hdiag]
    rw [hat, hpair, ← hnorm, ← hat, h2]
    norm_num
  have hg3 : L.quadraticForm (x (Fin.last 6)) = 3 := by rw [quadraticForm, hx]; decide +kernel
  have hrootg : 6 = (pairV L X (x (Fin.last 6))) ⬝ᵥ (adjE7 *ᵥ pairV L X (x (Fin.last 6))) +
      t (Fin.last 6) ^ 2 * D := by
    rw [hat, hpair, ← hnorm, ← hat, hg3]
    norm_num
  obtain ⟨r, b, m, hr, hq, hvq⟩ := e7_class q
  by_cases hA : ∃ i, t (Fin.castSucc i) ≠ 0
  · -- a root of `A₆` off `E₇`: `D = 1` or `D = 4`
    exfalso
    obtain ⟨i₀, hi₀⟩ := hA
    have hD14 : D = 1 ∨ D = 4 := by
      have h := hrootA i₀
      obtain ⟨h0, h03⟩ := val7_facts (pairV L X (x (Fin.castSucc i₀)))
      rcases sq_cases (t (Fin.castSucc i₀)) with h1 | h1 | h1 | h1
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) hi₀
      · rw [h1] at h; omega
      · rw [h1] at h; omega
      · nlinarith
    rcases hD14 with hD1 | hD4
    · -- `D = 1`: then `q` is in the class of `e₆`, and the norm 3 of `g` is impossible mod 4
      rcases hr with rfl | rfl
      · rw [hvq] at hDq; omega
      set tg := t (Fin.last 6)
      have hw : pairV L X (x (Fin.last 6)) =
          tg • Pi.single 6 1 + rootE7.gram *ᵥ (a (Fin.last 6) + tg • b) := by
        rw [hat, hpair, hq, mulVec_add, mulVec_smul, one_smul, smul_add]
        abel
      have h := hrootg
      rw [hw, val_class rootE7.gram adjE7 2 adjugateE7_mul adjugateE7_symm 6 _ tg,
        show adjE7 6 6 = 3 by decide +kernel, hD1] at h
      obtain ⟨m', hm'⟩ := rootE7_even (a (Fin.last 6) + tg • b)
      rw [hm'] at h
      generalize tg ^ 2 = T at h
      generalize tg * (a (Fin.last 6) + tg • b) 6 = u at h
      have : 2 * tg * 2 * (a (Fin.last 6) + tg • b) 6 = 4 * (tg * (a (Fin.last 6) + tg • b) 6) :=
        by ring
      omega
    · -- `D = 4`: the roots of `A₆` off `E₇` are orthogonal to it
      have htype : ∀ i, t (Fin.castSucc i) ≠ 0 → pairV L X (x (Fin.castSucc i)) = 0 := by
        intro i hi
        have h := hrootA i
        obtain ⟨h0, -⟩ := val7_facts (pairV L X (x (Fin.castSucc i)))
        rw [hD4] at h
        have ht : 1 ≤ t (Fin.castSucc i) ^ 2 := by
          rcases sq_cases (t (Fin.castSucc i)) with h1 | h1 | h1 | h1
          · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) hi
          all_goals omega
        exact val7_eq_zero (by nlinarith)
      rcases types_connected L X y rootA6.gram rootA6_connected (fun i => x (Fin.castSucc i)) hxA
        (fun i => a (Fin.castSucc i)) (fun i => t (Fin.castSucc i)) (fun i => hat _) htype with
        h | h
      · exact hi₀ (h i₀)
      · have := card_le_of_represents (represents_of_orthogonal L X rootE7 hX rootA6 _ hxA h)
        simp at this
  · push Not at hA
    -- `A₆` lies in `E₇`
    have hAX : ∀ i, x (Fin.castSucc i) = X *ᵥ a (Fin.castSucc i) := fun i => by
      rw [hat, hA i, zero_smul, add_zero]
    by_cases hg : t (Fin.last 6) = 0
    · exfalso
      have := represents_of_span L X rootE7 hX latticeT7 x hx a fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hat, hg, zero_smul, add_zero]
        · exact hAX j
      obtain ⟨c, hc⟩ := det_eq_sq_mul_of_represents this
      rw [latticeT7_det, rootE7_det] at hc
      omega
    have hDcases : (D = 6 ∧ pairV L X (x (Fin.last 6)) ⬝ᵥ (adjE7 *ᵥ pairV L X (x (Fin.last 6))) = 0)
        ∨ D = 3 ∨ D = 2 := by
      have h := hrootg
      obtain ⟨h0, h03⟩ := val7_facts (pairV L X (x (Fin.last 6)))
      rcases sq_cases (t (Fin.last 6)) with h1 | h1 | h1 | h1
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) hg
      · rw [h1] at h; omega
      · rw [h1] at h; omega
      · nlinarith
    rcases hDcases with ⟨hD6, h0⟩ | hD3 | hD2
    · -- `D = 6`: then `g` is orthogonal to `E₇`, but it pairs 1 with a root of `A₆`
      exfalso
      have hw := val7_eq_zero h0
      have h1 := hx (Fin.castSucc 1) (Fin.last 6)
      rw [hAX, bilinearForm_mulVec_left, hw, dotProduct_zero] at h1
      revert h1
      decide +kernel
    · -- `D = 3`: the class of `q` gives `E₇6[1½]`
      rcases hr with rfl | rfl
      · exfalso; rw [hvq] at hDq; omega
      obtain ⟨az, tz, htz, hpz⟩ : ∃ (az : Fin 7 → ℤ) (tz : ℤ), tz ^ 2 = 1 ∧
          pairV L X (X *ᵥ az + tz • y) = Pi.single 6 1 := by
        refine ⟨-b, 1, by norm_num, ?_⟩
        rw [hpair, hq, mulVec_neg, one_smul, one_smul]
        abel
      set z := X *ᵥ az + tz • y
      have hz3 : L.quadraticForm z = 3 := by
        have h : 2 * L.quadraticForm z = _ := hnorm az tz
        rw [← hpair, hpz, htz, hD3] at h
        have : (Pi.single (6 : Fin 7) (1 : ℤ)) ⬝ᵥ (adjE7 *ᵥ Pi.single 6 1) = 3 := by
          decide +kernel
        rw [this] at h
        omega
      have hrep : L.Represents gluedE7 := by
        refine represents_of_ext L X z gluedE7 ?_ ?_ ?_
        · rw [hX]; decide +kernel
        · rw [hpz]; decide +kernel
        · rw [hz3]; decide +kernel
      exact isometric_of_represents hrep (by rw [gluedE7_det]; exact Int.prime_three.squarefree)
    · -- `D = 2`: `q ∈ E₇ ℤ⁷`, and `y - X b` has norm one
      exfalso
      rcases hr with rfl | rfl
      · apply hL (X *ᵥ (-b) + (1 : ℤ) • y)
        have hp0 : rootE7.gram *ᵥ (-b) + (1 : ℤ) • q = 0 := by
          rw [hq, mulVec_neg]
          simp
        have h := hnorm (-b) 1
        rw [hp0, mulVec_zero, dotProduct_zero, hD2] at h
        omega
      · rw [hvq] at hDq; omega

end KimKimOh
