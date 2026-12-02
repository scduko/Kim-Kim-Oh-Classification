import KimKimOh.Classification.Sufficiency6.E6Rep
import KimKimOh.Genus.KimOh9
import KimKimOh.Genus.List5.I8
import KimKimOh.Classification.Sufficiency8.Nine

/-!
# Senary sums of squares are represented by `E₆ ⊥ I₇`

Kim–Oh (J. Number Theory 63, 1997), Propositions 3.1, 3.2 and 3.4, with the code arguments of
`E6Rep.lean` in place of their Proposition 4.3. Let `ℓ = Xᵀ X` with `X : ℤ^{N×6}`, `det ℓ ≠ 0`, and
write `Q(c) = cᵀ adj(ℓ) c`, so that `det (ℓ − c cᵀ) = det ℓ − Q(c)` (`det_sub_vecMulVec`) and `Q` is
additive modulo 2 (`two_dvd_quad_sum`).

* `det ℓ` even: `ℓ → I₉` (`KimOh9.kimOh9`), so `ℓ → I₁₀ → E₆ ⊥ I₇` (`represents_I10`).
* `det ℓ` odd, `ℓ` odd: some row `c` of `X` has `Q(c)` odd, since `Q(ℓ eₖ) = det ℓ · ℓₖₖ` and
  `ℓ eₖ = ∑ⱼ Xⱼₖ Xⱼ` (`exists_odd_row`). Then `ℓ − c cᵀ`, the Gram matrix of the other rows, has
  even determinant, so it is represented by `I₉` (`represents_I9_of_even`: by `kimOh9` if it is
  nondegenerate, and by `I₈` through a basis of the image of `X` otherwise, `exists_factor`), and
  `ℓ → I₁₀` (`sumOfSquares_odd`).
* `det ℓ` odd, `ℓ` even: a row `c` with `c₀` odd; `Q(c)` is even (`det ℓ · Q(c) = yᵀ ℓ y` with
  `y = adj(ℓ) c`), so `ℓ − c cᵀ` is odd of odd determinant, `ℓ − c cᵀ → I₁₀` and `ℓ → I₁₁`, with
  even column sums (`sumOfSquares_even`); then `represents_I11_even`.
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency6

open GramLattice EvenCoords Classification.Sufficiency8

/-! ### The matrix determinant lemma -/

theorem det_sub_vecMulVec_field {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.det ≠ 0) (c : Fin n → K) : (A - vecMulVec c c).det =
    A.det - c ⬝ᵥ (A.adjugate *ᵥ c) := by
  have key := det_add_mul (A := A) (replicateCol (Fin 1) c) (-replicateRow (Fin 1) c)
    (isUnit_iff_ne_zero.mpr hA)
  have e1 : A + replicateCol (Fin 1) c * -replicateRow (Fin 1) c = A - vecMulVec c c := by
    ext i j
    simp [vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
  have e2 : (1 + -replicateRow (Fin 1) c * A⁻¹ * replicateCol (Fin 1) c).det =
      1 - c ⬝ᵥ (A⁻¹ *ᵥ c) := by
    rw [det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.neg_apply,
      replicateRow_apply, replicateCol_apply, dotProduct, mulVec, sub_eq_add_neg, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  rw [e1, e2, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul,
      smul_eq_mul] at key
  rw [key]
  field_simp

theorem det_sub_vecMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) (c : Fin n → ℤ) :
    (A - vecMulVec c c).det = A.det - c ⬝ᵥ (A.adjugate *ᵥ c) := by
  apply (Int.cast_injective (α := ℚ))
  set f := Int.castRingHom ℚ
  have hdet : ∀ B : Matrix (Fin n) (Fin n) ℤ, ((B.det : ℤ) : ℚ) = (B.map f).det := fun B => by
    rw [← eq_intCast f, RingHom.map_det]; rfl
  have hA' : (A.map f).det ≠ 0 := by rw [← hdet]; exact_mod_cast hA
  have h1 : (A - vecMulVec c c).map f = A.map f -
      vecMulVec (fun i => (c i : ℚ)) (fun i => (c i : ℚ)) := by
    ext i j; simp [f, vecMulVec_apply]
  have hadj : (A.map f).adjugate = A.adjugate.map f := (RingHom.map_adjugate f A).symm
  rw [hdet, h1, det_sub_vecMulVec_field _ hA', ← hdet, hadj]
  push_cast
  simp [f, dotProduct, mulVec]

/-! ### The quadratic form `c ↦ cᵀ adj(ℓ) c` modulo 2 -/

/-- `cᵀ adj(A) c`. -/
def quadAdjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) : ℤ :=
  c ⬝ᵥ (A.adjugate *ᵥ c)

theorem quadAdjugate_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Aᵀ = A) (u v : Fin n → ℤ) :
    quadAdjugate A (u + v) = quadAdjugate A u + quadAdjugate A v +
    2 * (u ⬝ᵥ (A.adjugate *ᵥ v)) := by
  have hadj : A.adjugateᵀ = A.adjugate := by rw [adjugate_transpose, hA]
  have hs : v ⬝ᵥ (A.adjugate *ᵥ u) = u ⬝ᵥ (A.adjugate *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hadj, dotProduct_comm]
  simp only [quadAdjugate, mulVec_add, dotProduct_add, add_dotProduct]
  linarith

theorem quadAdjugate_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (v : Fin n → ℤ) :
    quadAdjugate A (a • v) = a ^ 2 * quadAdjugate A v := by
  simp only [quadAdjugate, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- `Q(∑ᵢ fᵢ) ≡ ∑ᵢ Q(fᵢ) (mod 2)`. -/
theorem two_dvd_quad_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Aᵀ = A) {ι : Type*}
    (S : Finset ι) (f : ι → Fin n → ℤ) :
    2 ∣ quadAdjugate A (∑ i ∈ S, f i) - ∑ i ∈ S, quadAdjugate A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [quadAdjugate]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quadAdjugate_add hA]
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + f a ⬝ᵥ (A.adjugate *ᵥ ∑ i ∈ S, f i), by linarith⟩

/-- The rows of `X`. -/
theorem transpose_mul_mulVec_single {N n : ℕ} (X : Matrix (Fin N) (Fin n) ℤ) (k : Fin n) :
    (Xᵀ * X) *ᵥ Pi.single k 1 = ∑ j, X j k • X j := by
  ext l
  simp [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]

/-- **A row `c` with `Q(c)` odd**, if `ℓ = Xᵀ X` is odd with odd determinant. -/
theorem exists_odd_row {N : ℕ} (X : Matrix (Fin N) (Fin 6) ℤ) (hdet : ¬ 2 ∣ (Xᵀ * X).det)
    (hodd : ∃ i, ¬ 2 ∣ (Xᵀ * X) i i) : ∃ j, ¬ 2 ∣ quadAdjugate (Xᵀ * X) (X j) := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := hodd
  set A := Xᵀ * X
  have hA : Aᵀ = A := by simp [A]
  have h1 := two_dvd_quad_sum hA Finset.univ fun j => X j k • X j
  have h2 : 2 ∣ ∑ j, quadAdjugate A (X j k • X j) :=
    Finset.dvd_sum fun j _ => by rw [quadAdjugate_smul]; exact dvd_mul_of_dvd_right (h j) _
  rw [← transpose_mul_mulVec_single] at h1
  have h3 : quadAdjugate A (A *ᵥ Pi.single k 1) = A.det * A k k := by
    rw [quadAdjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul]
    simp [mulVec, dotProduct, Pi.single_apply]
  have h4 : 2 ∣ A.det * A k k := by
    rw [← h3]
    have := dvd_add h1 h2
    simpa using this
  rcases Int.prime_two.dvd_or_dvd h4 with h | h
  · exact hdet h
  · exact hk h

/-! ### Parities -/

theorem gram_standard_any (N : ℕ) : (standardLattice N).gram = 1 := by
  ext i j; simp [standardLattice, diagonalLattice, Matrix.one_apply]

theorem zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

/-- `zᵀ Xᵀ X z` is even if the diagonal of `Xᵀ X` is even. -/
theorem two_dvd_quad_of_even {N n : ℕ} (X : Matrix (Fin N) (Fin n) ℤ) (hev : ∀ i, 2 ∣ (Xᵀ * X) i i)
    (z : Fin n → ℤ) : 2 ∣ z ⬝ᵥ ((Xᵀ * X) *ᵥ z) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hcol : ∀ l, (∑ r, (X r l : ZMod 2)) = 0 := fun l => by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hev l)
    simp only [Matrix.mul_apply, transpose_apply] at h
    push_cast at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => by rw [← sq, zmod2_sq]
  have e : z ⬝ᵥ ((Xᵀ * X) *ᵥ z) = (X *ᵥ z) ⬝ᵥ (X *ᵥ z) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e]
  push_cast [dotProduct, mulVec]
  calc ∑ r, (∑ l, (X r l : ZMod 2) * (z l : ZMod 2)) * (∑ l, (X r l : ZMod 2) * (z l : ZMod 2))
      = ∑ r, ∑ l, (X r l : ZMod 2) * (z l : ZMod 2) :=
        Finset.sum_congr rfl fun r _ => by rw [← sq, zmod2_sq]
    _ = ∑ l, (∑ r, (X r l : ZMod 2)) * (z l : ZMod 2) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    _ = 0 := by simp [hcol]

theorem quadAdjugate_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Aᵀ = A) (v : Fin n → ℤ) :
    quadAdjugate A (A *ᵥ v) = A.det * (v ⬝ᵥ (A *ᵥ v)) := by
  have e : A.adjugate *ᵥ (A *ᵥ v) = A.det • v := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [quadAdjugate, e, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hA,
    dotProduct_comm]

/-- **`Q(c)` is even** if `ℓ = Xᵀ X` is even with odd determinant. -/
theorem two_dvd_quadAdjugate_of_even {N n : ℕ} (X : Matrix (Fin N) (Fin n) ℤ)
    (hev : ∀ i, 2 ∣ (Xᵀ * X) i i)
    (hdet : ¬ 2 ∣ (Xᵀ * X).det) (c : Fin n → ℤ) : 2 ∣ quadAdjugate (Xᵀ * X) c := by
  set A := Xᵀ * X
  have hA : Aᵀ = A := by simp [A]
  set y := A.adjugate *ᵥ c
  have hy : A *ᵥ y = A.det • c := by rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have e1 : quadAdjugate A (A *ᵥ y) = A.det * (y ⬝ᵥ (A *ᵥ y)) := quadAdjugate_mulVec hA y
  have e2 : quadAdjugate A (A *ᵥ y) = A.det ^ 2 * quadAdjugate A c := by rw [hy, quadAdjugate_smul]
  have hne : A.det ≠ 0 := fun h => hdet (h ▸ dvd_zero 2)
  have e3 : A.det * quadAdjugate A c = y ⬝ᵥ (A *ᵥ y) := by
    have := e1.symm.trans e2
    have h' : A.det * (y ⬝ᵥ (A *ᵥ y)) = A.det * (A.det * quadAdjugate A c) := by rw [this]; ring
    exact (mul_left_cancel₀ hne h').symm
  have h4 : 2 ∣ A.det * quadAdjugate A c := by rw [e3]; exact two_dvd_quad_of_even X hev y
  rcases Int.prime_two.dvd_or_dvd h4 with h | h
  · exact absurd h hdet
  · exact h

theorem two_dvd_det_of_column {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin n)
    (h : ∀ i, 2 ∣ A i k) :
    2 ∣ A.det := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have e : ((A.det : ℤ) : ZMod 2) = (A.map (Int.castRingHom (ZMod 2))).det := by
    rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det]; rfl
  rw [e]
  exact det_eq_zero_of_column_eq_zero k fun i => by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (h i)

theorem gram_updateRow_zero {N n : ℕ} (X : Matrix (Fin N) (Fin n) ℤ) (j : Fin N) :
    (X.updateRow j 0)ᵀ * X.updateRow j 0 = Xᵀ * X - vecMulVec (X j) (X j) := by
  ext k l
  simp only [Matrix.mul_apply, transpose_apply, updateRow_apply, Matrix.sub_apply, vecMulVec_apply]
  have : ∀ r, (if r = j then (0 : Fin n → ℤ) k else X r k) *
      (if r = j then (0 : Fin n → ℤ) l else X r l) =
      X r k * X r l - if r = j then X j k * X j l else 0 := fun r => by
    by_cases h : r = j
    · subst h; simp
    · simp [h]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### A basis of the image -/

/-- **A basis of the image** of `X`: `X = B C` with `B` injective and `C` onto. -/
theorem exists_factor {N n : ℕ} (X : Matrix (Fin N) (Fin n) ℤ) :
    ∃ (r : ℕ) (B : Matrix (Fin N) (Fin r) ℤ) (C : Matrix (Fin r) (Fin n) ℤ)
      (W : Matrix (Fin n) (Fin r) ℤ),
      X = B * C ∧ (∀ y, B *ᵥ y = 0 → y = 0) ∧ C * W = 1 := by
  classical
  set R := LinearMap.range X.mulVecLin
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin N)) R
  have hcol : ∀ l : Fin n, X *ᵥ Pi.single l 1 ∈ R := fun l => ⟨_, rfl⟩
  have hb : ∀ k, ∃ w : Fin n → ℤ, X *ᵥ w = (b k : Fin N → ℤ) := fun k => (b k).2
  choose w hw using hb
  set B : Matrix (Fin N) (Fin r) ℤ := Matrix.of fun i k => (b k : Fin N → ℤ) i
  set C : Matrix (Fin r) (Fin n) ℤ := Matrix.of fun k l => b.repr ⟨_, hcol l⟩ k
  have hBv : ∀ v : R, B *ᵥ (fun k => b.repr v k) = (v : Fin N → ℤ) := fun v => by
    have h := congrArg (fun u : R => (u : Fin N → ℤ)) (b.sum_repr v)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    ext i
    simp [B, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hXBC : X = B * C := by
    ext i l
    have h := congrFun (hBv ⟨_, hcol l⟩) i
    simp only [mulVec, dotProduct] at h
    rw [Matrix.mul_apply]
    simp only [C, of_apply]
    rw [h]
    simp [Pi.single_apply]
  have hB : ∀ y, B *ᵥ y = 0 → y = 0 := by
    intro y hy
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent y
    funext k
    refine hli (Subtype.ext ?_) k
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simp only [Submodule.coe_smul]
    rw [← hy]
    ext i
    simp [B, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨r, B, C, Matrix.of fun l k => w k l, hXBC, hB, ?_⟩
  ext k k'
  have hk : B *ᵥ (C *ᵥ w k') = B *ᵥ Pi.single k' 1 := by
    rw [mulVec_mulVec, ← hXBC, hw k']
    ext i; simp [B, mulVec, dotProduct, Pi.single_apply]
  have := congrFun (hB (C *ᵥ w k' - Pi.single k' 1) (by rw [mulVec_sub, hk, sub_self])) k
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  have h2 : ∑ j, C k j * w k' j = if k = k' then 1 else 0 := by
    have h3 : (C *ᵥ w k') k = ∑ j, C k j * w k' j := rfl
    rw [← h3, this, Pi.single_apply]
  simp only [Matrix.mul_apply, of_apply, Matrix.one_apply]
  exact h2

/-- **Kim–Oh, Proposition 3.1, for semidefinite forms**: `Xᵀ X` (`X : ℤ^{N×6}`) of even determinant
is represented by `I₉`. -/
theorem represents_I9_of_even {N : ℕ} (X : Matrix (Fin N) (Fin 6) ℤ) (hev : 2 ∣ (Xᵀ * X).det) :
    ∃ Y : Matrix (Fin 9) (Fin 6) ℤ, Yᵀ * Y = Xᵀ * X := by
  classical
  by_cases h0 : (Xᵀ * X).det = 0
  · obtain ⟨r, B, C, W, hBC, hB, hCW⟩ := exists_factor X
    have hr6 : r ≤ 6 := by
      have h1 : (C * W).rank ≤ C.rank := rank_mul_le_left C W
      have h2 : C.rank ≤ 6 := rank_le_width C
      rw [hCW, rank_one, Fintype.card_fin] at h1
      omega
    have hBB : (Bᵀ * B).det ≠ 0 := by
      intro h
      obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      apply hy0
      apply hB
      have : (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hy, zero_dotProduct]
      exact dotProduct_self_eq_zero.mp this
    have hr5 : r ≤ 5 := by
      by_contra hr
      have hr' : r = 6 := by omega
      subst hr'
      have hC : C.det ≠ 0 := by
        intro h
        have := congrArg Matrix.det hCW
        rw [det_mul, h, zero_mul, det_one] at this
        exact zero_ne_one this
      have e : (Xᵀ * X).det = C.det ^ 2 * (Bᵀ * B).det := by
        rw [hBC, transpose_mul, show Cᵀ * Bᵀ * (B * C) = Cᵀ * (Bᵀ * B) * C by
          simp only [Matrix.mul_assoc], det_mul, det_mul, det_transpose]
        ring
      rw [e] at h0
      exact mul_ne_zero (pow_ne_zero 2 hC) hBB h0
    let T : GramLattice (Fin r) := ⟨Bᵀ * (standardLattice N).gram * B, posDef_pullback_int _ hB⟩
    obtain ⟨V, hV⟩ := List5.I8.isUniversal hr5 T
    refine ⟨stack (V * C) (0 : Matrix (Fin 1) (Fin 6) ℤ), ?_⟩
    rw [stack_gram, Matrix.mul_zero, add_zero, hBC]
    change Vᵀ * (standardLattice 8).gram * V = Bᵀ * (standardLattice N).gram * B at hV
    rw [gram_standard_any, gram_standard_any, Matrix.mul_one, Matrix.mul_one] at hV
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV]
    simp only [Matrix.mul_assoc]
  · have hinj : ∀ y, X *ᵥ y = 0 → y = 0 := fun y hy => by
      by_contra hy0
      exact h0 (Matrix.exists_mulVec_eq_zero_iff.mp
          ⟨y, hy0, by rw [← mulVec_mulVec, hy, mulVec_zero]⟩)
    let T : GramLattice (Fin 6) := ⟨Xᵀ * (standardLattice N).gram * X, posDef_pullback_int _ hinj⟩
    have hT : T.gram = Xᵀ * X := by
      show Xᵀ * (standardLattice N).gram * X = _
      rw [gram_standard_any, Matrix.mul_one]
    obtain ⟨V, hV⟩ := KimOh9.kimOh9 T (by rw [hT]; exact hev)
    refine ⟨V, ?_⟩
    rw [← hT, ← hV, gram_standard_any, Matrix.mul_one]

/-! ### Kim–Oh, Propositions 3.2 and 3.4 -/

/-- **Kim–Oh, Proposition 3.2**: `Xᵀ X` odd of odd determinant is represented by `I₁₀`. -/
theorem sumOfSquares_odd {N : ℕ} (X : Matrix (Fin N) (Fin 6) ℤ) (hdet : ¬ 2 ∣ (Xᵀ * X).det)
    (hodd : ∃ i, ¬ 2 ∣ (Xᵀ * X) i i) : ∃ Y : Matrix (Fin 10) (Fin 6) ℤ, Yᵀ * Y = Xᵀ * X := by
  obtain ⟨j, hj⟩ := exists_odd_row X hdet hodd
  have hne : (Xᵀ * X).det ≠ 0 := fun h => hdet (h ▸ dvd_zero 2)
  have hev : 2 ∣ ((X.updateRow j 0)ᵀ * X.updateRow j 0).det := by
    rw [gram_updateRow_zero, det_sub_vecMulVec _ hne]
    unfold quadAdjugate at hj
    omega
  obtain ⟨Y9, hY9⟩ := represents_I9_of_even _ hev
  refine ⟨stack Y9 (Matrix.of fun (_ : Fin 1) l => X j l), ?_⟩
  rw [stack_gram, hY9, gram_updateRow_zero]
  ext k l
  simp [vecMulVec_apply, Matrix.mul_apply]

/-- **Kim–Oh, Proposition 3.4**: `Xᵀ X` even of odd determinant is represented by `I₁₁`. -/
theorem sumOfSquares_even {N : ℕ} (X : Matrix (Fin N) (Fin 6) ℤ) (hdet : ¬ 2 ∣ (Xᵀ * X).det)
    (hev : ∀ i, 2 ∣ (Xᵀ * X) i i) : ∃ Y : Matrix (Fin 11) (Fin 6) ℤ, Yᵀ * Y = Xᵀ * X := by
  obtain ⟨j, hj⟩ : ∃ j, ¬ 2 ∣ X j 0 := by
    by_contra h
    push Not at h
    exact hdet (two_dvd_det_of_column _ 0 fun k => by
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun j _ => by rw [transpose_apply]; exact dvd_mul_of_dvd_right (h j) _)
  have hne : (Xᵀ * X).det ≠ 0 := fun h => hdet (h ▸ dvd_zero 2)
  have hQ := two_dvd_quadAdjugate_of_even X hev hdet (X j)
  have hdet' : ¬ 2 ∣ ((X.updateRow j 0)ᵀ * X.updateRow j 0).det := by
    rw [gram_updateRow_zero, det_sub_vecMulVec _ hne]
    unfold quadAdjugate at hQ
    omega
  have hodd' : ¬ 2 ∣ ((X.updateRow j 0)ᵀ * X.updateRow j 0) 0 0 := by
    rw [gram_updateRow_zero, Matrix.sub_apply, vecMulVec_apply]
    have h00 := hev 0
    have hjj : ¬ 2 ∣ X j 0 * X j 0 := fun h => (Int.prime_two.dvd_or_dvd h).elim hj hj
    omega
  obtain ⟨Y10, hY10⟩ := sumOfSquares_odd _ hdet' ⟨0, hodd'⟩
  refine ⟨stack Y10 (Matrix.of fun (_ : Fin 1) l => X j l), ?_⟩
  rw [stack_gram, hY10, gram_updateRow_zero]
  ext k l
  simp [vecMulVec_apply, Matrix.mul_apply]

theorem two_dvd_column_sum {N n : ℕ} (Y : Matrix (Fin N) (Fin n) ℤ) (l : Fin n)
    (h : 2 ∣ (Yᵀ * Y) l l) :
    2 ∣ ∑ i, Y i l := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
  simp only [Matrix.mul_apply, transpose_apply] at h'
  push_cast at h' ⊢
  rw [← h']
  exact Finset.sum_congr rfl fun r _ => by rw [← sq, zmod2_sq]

/-- **Senary sums of squares are represented by `E₆ ⊥ I₇`.** -/
theorem sumOfSquares_E6I7 (S : GramLattice (Fin 6)) {N : ℕ} (X : Matrix (Fin N) (Fin 6) ℤ)
    (hX : Xᵀ * X = S.gram) :
    (orthogonalSumFin rootE6 (standardLattice 7)).Represents S := by
  by_cases h2 : 2 ∣ S.gram.det
  · obtain ⟨V, hV⟩ := KimOh9.kimOh9 S h2
    rw [gram_standard_any, Matrix.mul_one] at hV
    obtain ⟨A, B, hAB⟩ := represents_I10 (stack V (0 : Matrix (Fin 1) (Fin 6) ℤ))
    rw [stack_gram, Matrix.mul_zero, add_zero, hV] at hAB
    exact represents_E6I7 S A B hAB
  · rw [← hX] at h2
    by_cases hodd : ∃ i, ¬ 2 ∣ (Xᵀ * X) i i
    · obtain ⟨Y, hY⟩ := sumOfSquares_odd X h2 hodd
      obtain ⟨A, B, hAB⟩ := represents_I10 Y
      exact represents_E6I7 S A B (by rw [hAB, hY, hX])
    · push Not at hodd
      obtain ⟨Y, hY⟩ := sumOfSquares_even X h2 hodd
      obtain ⟨A, B, hAB⟩ :=
          represents_I11_even Y fun l => two_dvd_column_sum Y l (by rw [hY]; exact hodd l)
      exact represents_E6I7 S A B (by rw [hAB, hY, hX])

end KimKimOh.Classification.Sufficiency6
