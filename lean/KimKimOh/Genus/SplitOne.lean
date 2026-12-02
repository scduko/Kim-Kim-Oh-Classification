import KimKimOh.Genus.NAry

/-!
# Splitting off `⟨1⟩` at an odd prime

`split_one_odd`: at an odd prime `p`, if `K'` (of any rank) represents every form of rank `m ≥ 3`
and nonzero determinant over `ℤ_p`, then `⟨1⟩ ⊥ K'` represents every form of rank `m + 1` and
nonzero determinant. Induction on the valuation of the determinant:

* a unit is moved to `T₀₀` (`exists_unit_pivot`) and split off (`oddS`); if `T₀₀` is a square,
  `⟨T₀₀⟩ ≅ ⟨1⟩` and `K'` takes the rest;
* if `T ≅ ⟨u⟩ ⊥ ⟨v⟩ ⊥ R` with `u`, `v` non-squares, `⟨u, v⟩ ≅ ⟨1, uv⟩`;
* otherwise `T ≡ 0`, or `T ≅ ⟨u⟩ ⊥ p R₁`, and an isotropic vector of `T/p`, resp. `R₁`, modulo `p`
  gives an integral superlattice of index `p` (`superlattice`).
-/

open Matrix

namespace KimKimOh.SplitOne

open Local LocalRank3 OddNormalForm NAry LocalRank2 Local.OddPrime

variable {n : ℕ}

/-! ### The superlattice step -/

/-- The basis with first vector `v` and the other standard vectors. -/
def columnBasis (v : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => Fin.cases (v i) (fun j' => if i = j'.succ then 1 else 0) j

@[simp] theorem columnBasis_zero (v : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    columnBasis v i 0 = v i := rfl
@[simp] theorem columnBasis_succ (v : Fin (n + 1) → ℤ) (i : Fin (n + 1)) (j : Fin n) :
    columnBasis v i j.succ = if i = j.succ then 1 else 0 := rfl

theorem columnBasis_det (v : Fin (n + 1) → ℤ) : (columnBasis v).det = v 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [columnBasis, Fin.prod_univ_succ]
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j' =>
      have : i ≠ j'.succ := ne_of_lt hij
      simp [columnBasis, this]

/-- **An integral superlattice of index `p`.** If `p ∤ v₀`, `p² ∣ vᵀ T v` and `p ∣ vᵀ T`, then
`T ⊆ T'` for an integral `T'` with `p² det T' = v₀² det T`. -/
theorem superlattice {p : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hT : Tᵀ = T)
    (v : Fin (n + 1) → ℤ)
    (hv2 : (p : ℤ) ^ 2 ∣ v ⬝ᵥ (T *ᵥ v)) (hv1 : ∀ j, (p : ℤ) ∣ ∑ i, v i * T i j) :
    ∃ T' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, T'ᵀ = T' ∧ (p : ℤ) ^ 2 * T'.det = v 0 ^ 2 * T.det ∧
      ∀ {ι : Type} [Fintype ι] (K : Matrix ι ι ℤ), LocallyRepresents K T' p →
        LocallyRepresents K ((columnBasis v)ᵀ * T * columnBasis v) p := by
  set P := columnBasis v
  set S := Pᵀ * T * P with hS
  have hSs : Sᵀ = S := by
    rw [hS, transpose_mul, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
  have hS00 : S 0 0 = v ⬝ᵥ (T *ᵥ v) := by
    simp only [hS, P, Matrix.mul_apply, Matrix.transpose_apply, columnBasis_zero,
      dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS0s (j : Fin n) : S 0 j.succ = ∑ i, v i * T i j.succ := by
    simp [hS, P, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  obtain ⟨a, ha⟩ := hv2
  choose b hb using fun j : Fin n => hv1 j.succ
  have hs (i j : Fin (n + 1)) : S j i = S i j := by simpa using congrFun (congrFun hSs i) j
  set T' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j =>
    Fin.cases (Fin.cases a (fun j' => b j') j)
        (fun i' => Fin.cases (b i') (fun j' => S i'.succ j'.succ) j) i
  set D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j =>
    if i = j then Fin.cases (p : ℤ) (fun _ => 1) i else 0
  have hD : Dᵀ * T' * D = S := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simp [D, T', Matrix.mul_apply, hS00, ha]; ring
      | succ j' => simp [D, T', Matrix.mul_apply, hS0s, hb]
    | succ i' => cases j using Fin.cases with
      | zero =>
        simp [D, T', Matrix.mul_apply]
        rw [hs 0 i'.succ, hS0s, hb, mul_comm]
      | succ j' => simp [D, T', Matrix.mul_apply]
  have hT's : T'ᵀ = T' := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => rfl
      | succ j' => rfl
    | succ i' => cases j using Fin.cases with
      | zero => rfl
      | succ j' => simpa [T'] using hs i'.succ j'.succ
  have hDdet : D.det = p := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [D, Fin.prod_univ_succ]
    · intro i j hij
      have : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      simp [D, this]
  refine ⟨T', hT's, ?_, fun K h => (h.trans (locallyRepresents_of_eq D hD p))⟩
  have := congrArg Matrix.det hD
  rw [det_mul, det_mul, det_transpose, hDdet, hS, det_mul, det_mul, det_transpose,
      columnBasis_det] at this
  linear_combination this

/-! ### Moving a unit to the corner -/

/-- `eₖ ↦ eₖ + eₗ`. -/
def shear (k l : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.updateCol 1 k (Pi.single k 1 + Pi.single l 1)

theorem shear_det {k l : Fin n} (hkl : k ≠ l) : (shear k l).det = 1 := by
  rw [shear, Matrix.det_updateCol_add]
  have h1 : Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℤ) k (Pi.single k 1) = 1 := by
    ext i j
    by_cases hj : j = k <;> by_cases hi : i = j <;> simp_all [Matrix.one_apply]
  have h2 : (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℤ) k (Pi.single l 1)).det = 0 := by
    have := Matrix.det_updateCol_eq_zero (M := (1 : Matrix (Fin n) (Fin n) ℤ)) (Ne.symm hkl)
    convert this using 3
    ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h1, h2, det_one, add_zero]

theorem shear_conj_kk {k l : Fin n} (T : Matrix (Fin n) (Fin n) ℤ) (hT : Tᵀ = T) :
    ((shear k l)ᵀ * T * shear k l) k k = T k k + 2 * T k l + T l l := by
  have hs : T l k = T k l := by simpa using congrFun (congrFun hT k) l
  simp [shear, Matrix.mul_apply, Matrix.transpose_apply, Pi.single_apply,
    Finset.sum_add_distrib, add_mul,
    mul_add, ite_mul, mul_ite]
  rw [hs]; ring

/-- **A unit in the corner.** A form with a unit entry is equivalent, by a change of basis of
determinant `±1`, to one with a unit at `(0, 0)`. -/
theorem exists_unit_pivot {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hT : Tᵀ = T) (h : ∃ i j, ¬ (p : ℤ) ∣ T i j) :
    ∃ T₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, T₁ᵀ = T₁ ∧ T₁.det = T.det ∧ ¬ (p : ℤ) ∣ T₁ 0 0 ∧
      ∀ {ι : Type} [Fintype ι] (K : Matrix ι ι ℤ),
      LocallyRepresents K T₁ p → LocallyRepresents K T p := by
  have hpZ := Nat.prime_iff_prime_int.mp hp
  -- a unit on the diagonal
  have diag : ∀ T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, Tᵀ = T → ∀ k, ¬ (p : ℤ) ∣ T k k →
      ∃ T₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, T₁ᵀ = T₁ ∧ T₁.det = T.det ∧ ¬ (p : ℤ) ∣ T₁ 0 0 ∧
        ∀ {ι : Type} [Fintype ι] (K : Matrix ι ι ℤ),
        LocallyRepresents K T₁ p → LocallyRepresents K T p := by
    intro T hT k hk
    refine ⟨T.submatrix (Equiv.swap 0 k) (Equiv.swap 0 k), ?_,
      Matrix.det_submatrix_equiv_self _ _, ?_,
      fun K h => h.trans (locallyRepresents_perm T _)⟩
    · rw [Matrix.transpose_submatrix, hT]
    · simpa using hk
  by_cases hd : ∃ k, ¬ (p : ℤ) ∣ T k k
  · obtain ⟨k, hk⟩ := hd
    exact diag T hT k hk
  push Not at hd
  obtain ⟨k, l, hkl⟩ := h
  have hne : k ≠ l := fun h => hkl (h ▸ hd k)
  set T' := (shear k l)ᵀ * T * shear k l
  have hT' : T'ᵀ = T' := by
    simp only [T', transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
  have hk' : ¬ (p : ℤ) ∣ T' k k := by
    rw [show T' k k = T k k + 2 * T k l + T l l from shear_conj_kk T hT]
    intro h
    have : (p : ℤ) ∣ 2 * T k l := by
      have := dvd_sub (dvd_sub h (hd k)) (hd l)
      rwa [show T k k + 2 * T k l + T l l - T k k - T l l = 2 * T k l by ring] at this
    rcases hpZ.dvd_or_dvd this with h2 | h2
    · exact hp2 (by
        have := Int.le_of_dvd (by norm_num) h2
        have := hp.two_le
        have h2' : (p : ℤ) = 2 := by omega
        exact_mod_cast h2')
    · exact hkl h2
  obtain ⟨T₁, h1, h2, h3, h4⟩ := diag T' hT' k hk'
  refine ⟨T₁, h1, ?_, h3, fun K h => (h4 K h).trans
    (locallyRepresents_conj hp _ rfl (by rw [shear_det hne]; exact hpZ.not_dvd_one))⟩
  rw [h2, det_mul, det_mul, det_transpose, shear_det hne]; ring

/-! ### `⟨1, uv⟩ ≅ ⟨u, v⟩` -/

/-- For units `u`, `v` (`p` odd), `⟨1, uv⟩` represents `⟨u, v⟩` over `ℤ_p`. -/
theorem rank2_one_uv {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (hv : ¬ (p : ℤ) ∣ v) : LocallyRepresents (rank2 1 0 (u * v)) (rank2 u 0 v) p := by
  have hu' := intCast_ne_zero_of_not_dvd hu
  have hv' := intCast_ne_zero_of_not_dvd hv
  obtain ⟨x, y, hxy⟩ := exists_sq_add (card_zmod_odd hp2) (one_ne_zero (α := ZMod p))
    (mul_ne_zero hu' hv') (u : ZMod p)
  obtain ⟨w, hw⟩ : ∃ w : ZMod p, (u : ZMod p) * w = 1 := ⟨_, mul_inv_cancel₀ hu'⟩
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, (v : ZMod p) * z = 1 := ⟨_, mul_inv_cancel₀ hv'⟩
  refine locallyRepresents_of_seed hp2 (TwoAdic.rank2_transpose _ _ _)
    (TwoAdic.rank2_transpose _ _ _)
    ⟨!![x, -(v : ZMod p) * y; y, x * w], !![x * w, y * w; -y, x * w * z], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rank2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hxy
    · linear_combination (v : ZMod p) * x * y * hw
    · linear_combination (v : ZMod p) * x * y * hw
    · linear_combination (u : ZMod p) * v * w ^ 2 * hxy -
        (v : ZMod p) * (u * w + 1) * (v * y ^ 2 - 1) * hw
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rank2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · linear_combination w * hxy + hw
    · linear_combination (v : ZMod p) * w * x * y * hw
    · linear_combination (v : ZMod p) * x * y * z * hw + x * y * hz
    · linear_combination (u : ZMod p) * v * w ^ 2 * z * hxy -
        (v : ZMod p) * z * (u * w + 1) * (v * y ^ 2 - 1) * hw + (1 - (v : ZMod p) * y ^ 2) * hz

/-! ### The induction -/

theorem orthogonalSumFin1_orthogonalSumFin1 (a b : ℤ) (R : Matrix (Fin n) (Fin n) ℤ) :
    orthogonalSumFin1 a (orthogonalSumFin1 b R) =
    orthogonalSumFin2 (rank2 a 0 b) R := by
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i <;>
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j <;> simp [rank2]

@[simp] theorem swap01_ss (i : Fin n) : Equiv.swap (0 : Fin (n + 2)) 1 i.succ.succ =
    i.succ.succ := by
  refine Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ?_
  rw [← Fin.succ_zero_eq_one]
  exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)

theorem one_represents_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (hsq : IsSquare ((u : ℤ) : ZMod p)) : LocallyRepresents !![1] !![u] p := by
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h =>
    (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  obtain ⟨w, hw, hdiv⟩ := exists_sq_class (j := 1) hu hp1 (by simpa using hsq)
  exact unit_represents hp2 hp1 hw hdiv

/-- `w` on the first three coordinates, `0` elsewhere. -/
def ext3 {m : ℕ} (w : Fin 3 → ℤ) : Fin m → ℤ :=
  fun i => if h : i.val < 3 then w ⟨i.val, h⟩ else 0

theorem sum_ext3 {m : ℕ} (hm : 3 ≤ m) (w : Fin 3 → ℤ) (f : Fin m → ℤ) :
    ∑ i, ext3 w i * f i = ∑ a : Fin 3, w a * f ⟨a.val, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map ⟨fun a : Fin 3 => (⟨a.val, by omega⟩ : Fin m),
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ext3 w (⟨a.val, by omega⟩ : Fin m) * f ⟨a.val, by omega⟩ = _
    simp [ext3, a.isLt]
  · intro i _ hi
    have : ¬ i.val < 3 :=
        fun h => hi (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [ext3, this]

theorem orthogonalSumFin1_quad_cases {n : ℕ} (u : ℤ) (R : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) :
    (Fin.cases 0 x : Fin (n + 1) → ℤ) ⬝ᵥ
      (orthogonalSumFin1 u R *ᵥ (Fin.cases 0 x : Fin (n + 1) → ℤ)) =
      x ⬝ᵥ (R *ᵥ x) := by
  simp only [dotProduct, mulVec]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp

theorem orthogonalSumFin1_column_cases {n : ℕ} (u : ℤ) (R : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) (j : Fin n) :
    ∑ i, (Fin.cases 0 x : Fin (n + 1) → ℤ) i * orthogonalSumFin1 u R i j.succ = ∑ i,
    x i * R i j := by
  rw [Fin.sum_univ_succ]
  simp

theorem orthogonalSumFin1_column0_cases {n : ℕ} (u : ℤ) (R : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) :
    ∑ i, (Fin.cases 0 x : Fin (n + 1) → ℤ) i * orthogonalSumFin1 u R i 0 = 0 := by
  rw [Fin.sum_univ_succ]
  simp

/-- **Splitting off `⟨1⟩` at an odd prime.** -/
theorem split_one_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {k r : ℕ}
    {K' : Matrix (Fin r) (Fin r) ℤ}
    (hK' : ∀ T : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ,
        Tᵀ = T → T.det ≠ 0 → LocallyRepresents K' T p) :
    ∀ T : Matrix (Fin (k + 3 + 1)) (Fin (k + 3 + 1)) ℤ, Tᵀ = T → T.det ≠ 0 →
      LocallyRepresents (orthogonalSumFin1 1 K') T p := by
  have hpZ := Nat.prime_iff_prime_int.mp hp.out
  have hcop (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (e : ℕ) : IsCoprime ((p : ℤ) ^ e) c :=
    ((hpZ.coprime_iff_not_dvd).mpr hc).pow_left
  suffices H : ∀ N : ℕ, ∀ T : Matrix (Fin (k + 3 + 1)) (Fin (k + 3 + 1)) ℤ, Tᵀ = T →
      ¬ (p : ℤ) ^ N ∣ T.det → LocallyRepresents (orthogonalSumFin1 1 K') T p by
    intro T hT hd
    exact H _ T hT fun h => (natAbs_le_of_pow_dvd hd h).ne' rfl |>.elim
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  -- the superlattice step
  have sl : ∀ T : Matrix (Fin (k + 3 + 1)) (Fin (k + 3 + 1)) ℤ, Tᵀ = T → ¬ (p : ℤ) ^ N ∣ T.det →
      ∀ (v : Fin (k + 3 + 1) → ℤ) (j₀ : Fin (k + 3 + 1)), ¬ (p : ℤ) ∣ v j₀ →
        (p : ℤ) ^ 2 ∣ v ⬝ᵥ (T *ᵥ v) → (∀ j, (p : ℤ) ∣ ∑ i, v i * T i j) →
          LocallyRepresents (orthogonalSumFin1 1 K') T p := by
    intro T hT hN v j₀ hv0 hv2 hv1
    set σ := Equiv.swap (0 : Fin (k + 3 + 1)) j₀
    set T' := T.submatrix σ σ
    set v' := v ∘ σ
    have hT' : T'ᵀ = T' := by simp only [T', Matrix.transpose_submatrix, hT]
    have hv2' : (p : ℤ) ^ 2 ∣ v' ⬝ᵥ (T' *ᵥ v') := by
      have : v' ⬝ᵥ (T' *ᵥ v') = v ⬝ᵥ (T *ᵥ v) := by
        simp only [v', T', dotProduct, mulVec, Function.comp, Matrix.submatrix_apply]
        calc ∑ i, v (σ i) * ∑ j, T (σ i) (σ j) * v (σ j)
            = ∑ i, v (σ i) * ∑ j, T (σ i) j * v j :=
              Finset.sum_congr rfl fun i _ => by rw [Equiv.sum_comp σ (fun j => T (σ i) j * v j)]
          _ = ∑ i, v i * ∑ j, T i j * v j := Equiv.sum_comp σ (fun i => v i * ∑ j, T i j * v j)
      rw [this]; exact hv2
    have hv1' : ∀ j, (p : ℤ) ∣ ∑ i, v' i * T' i j := by
      intro j
      have : ∑ i, v' i * T' i j = ∑ i, v i * T i (σ j) := by
        simp only [v', T', Function.comp, Matrix.submatrix_apply]
        exact Equiv.sum_comp σ (fun i => v i * T i (σ j))
      rw [this]; exact hv1 (σ j)
    have hv0' : ¬ (p : ℤ) ∣ v' 0 := by simpa [v', σ] using hv0
    obtain ⟨T'', hT'', hdet, htr⟩ := superlattice T' hT' v' hv2' hv1'
    have hdT' : T'.det = T.det := Matrix.det_submatrix_equiv_self σ T
    have hv0sq : ¬ (p : ℤ) ∣ v' 0 ^ 2 := fun h => hv0' (hpZ.dvd_of_dvd_pow h)
    have hrel : v' 0 ^ 2 * T.det = (p : ℤ) ^ 2 * T''.det := by rw [← hdT']; linarith [hdet]
    have hN2 : 2 ≤ N := by
      by_contra hlt
      apply hN
      have h2 : (p : ℤ) ^ 2 ∣ T.det := (hcop _ hv0sq 2).dvd_of_dvd_mul_left ⟨T''.det, hrel⟩
      exact (pow_dvd_pow (p : ℤ) (by omega : N ≤ 2)).trans h2
    have h' : ¬ (p : ℤ) ^ (N - 2) ∣ T''.det := fun ⟨t, ht⟩ => hN <|
      (hcop _ hv0sq N).dvd_of_dvd_mul_left
      ⟨t, by rw [hrel, ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN2]⟩
    have h1 := htr _ (ih (N - 2) (by omega) T'' hT'' h')
    exact (h1.trans (locallyRepresents_conj hp.out _ rfl (by rwa [columnBasis_det]))).trans
      (locallyRepresents_perm T σ)
  intro T hT hN
  have hdet : T.det ≠ 0 := fun h => hN (h ▸ dvd_zero _)
  by_cases hz : ∀ i j, (p : ℤ) ∣ T i j
  · -- `T ≡ 0`: an isotropic vector of `T / p` on the first three coordinates
    choose T₁ hT₁ using hz
    set g : Form3 :=
      ⟨T₁ ⟨0, by omega⟩ ⟨0, by omega⟩, T₁ ⟨0, by omega⟩ ⟨1, by omega⟩,
      T₁ ⟨1, by omega⟩ ⟨1, by omega⟩,
      T₁ ⟨0, by omega⟩ ⟨2, by omega⟩, T₁ ⟨1, by omega⟩ ⟨2, by omega⟩,
      T₁ ⟨2, by omega⟩ ⟨2, by omega⟩⟩
    obtain ⟨w, j, hwj, hw⟩ := exists_isotropic hp2 g
    have hs (i j : Fin (k + 3 + 1)) : T₁ j i = T₁ i j := by
      have h := congrFun (congrFun hT i) j
      simp only [Matrix.transpose_apply, hT₁] at h
      exact mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h
    refine sl T hT hN (ext3 w) ⟨j.val, by omega⟩ (by simpa [ext3] using hwj) ?_ ?_
    · obtain ⟨c, hc⟩ := hw
      refine ⟨c, ?_⟩
      have e : ext3 w ⬝ᵥ (T *ᵥ ext3 w) = (p : ℤ) * (w ⬝ᵥ (g.toMatrix *ᵥ w)) := by
        simp only [dotProduct, mulVec]
        rw [sum_ext3 (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show (∑ j, T ⟨a.val, by omega⟩ j * ext3 w j) = ∑ j,
          ext3 w j * T ⟨a.val, by omega⟩ j from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _, sum_ext3 (by omega)]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        fin_cases a <;> fin_cases b <;> simp [g, Form3.toMatrix, hT₁, hs] <;> ring
      rw [e, hc]; ring
    · intro j
      refine ⟨∑ i, ext3 w i * T₁ i j, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hT₁]; ring
  push Not at hz
  -- a unit in the corner, split off
  obtain ⟨T₁, hT₁s, hT₁d, hu, htr₁⟩ := exists_unit_pivot hp.out hp2 T hT hz
  set u := T₁ 0 0
  set R : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ := Matrix.of fun i j => u * reduced T₁ i j
  have hT₂ := oddS_conj T₁ hT₁s
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  have hRs : Rᵀ = R := by
    ext i j
    have := congrFun (congrFun hT₁s i.succ) j.succ
    simp only [Matrix.transpose_apply] at this
    simp only [R, reduced, Matrix.transpose_apply, Matrix.of_apply, this]; ring
  have hdetR : R.det ≠ 0 := by
    have := congrArg Matrix.det hT₂
    rw [det_mul, det_mul, det_transpose, oddS_det, orthogonalSumFin1_det, hT₁d] at this
    intro h0
    rw [h0, mul_zero] at this
    exact hdet (by
      have h2 : (u ^ (k + 3)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hu0)
      have : (u ^ (k + 3)) ^ 2 * T.det = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h2)
  have hudet : ¬ (p : ℤ) ∣ (oddS T₁).det := by
    rw [oddS_det]; exact fun h => hu (hpZ.dvd_of_dvd_pow h)
  have back : LocallyRepresents (orthogonalSumFin1 1 K') (orthogonalSumFin1 u R) p →
      LocallyRepresents (orthogonalSumFin1 1 K') T p := fun h =>
    htr₁ _ ((show LocallyRepresents (orthogonalSumFin1 1 K') ((oddS T₁)ᵀ * T₁ * oddS T₁) p by
      rw [← hT₂] at h; exact h).trans
      (locallyRepresents_conj hp.out _ rfl hudet))
  by_cases hsq : IsSquare ((u : ℤ) : ZMod p)
  · exact back (orthogonal1 (one_represents_sq hp2 hu hsq) (hK' R hRs hdetR))
  by_cases hRz : ∀ i j, (p : ℤ) ∣ R i j
  · -- `T ≅ ⟨u⟩ ⊥ p R₁`: an isotropic vector of `R₁`
    choose R₁ hR₁ using hRz
    set g : Form3 :=
      ⟨R₁ ⟨0, by omega⟩ ⟨0, by omega⟩, R₁ ⟨0, by omega⟩ ⟨1, by omega⟩,
      R₁ ⟨1, by omega⟩ ⟨1, by omega⟩,
      R₁ ⟨0, by omega⟩ ⟨2, by omega⟩, R₁ ⟨1, by omega⟩ ⟨2, by omega⟩,
      R₁ ⟨2, by omega⟩ ⟨2, by omega⟩⟩
    obtain ⟨w, j, hwj, hw⟩ := exists_isotropic hp2 g
    have hs (i j : Fin (k + 3)) : R₁ j i = R₁ i j := by
      have h := congrFun (congrFun hRs i) j
      simp only [Matrix.transpose_apply, hR₁] at h
      exact mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h
    set T₂ := orthogonalSumFin1 u R
    have hT₂s : T₂ᵀ = T₂ := by rw [orthogonalSumFin1_transpose, hRs]
    have hT₂N : ¬ (p : ℤ) ^ N ∣ T₂.det := by
      intro h
      apply hN
      have e : T₂.det = ((oddS T₁).det) ^ 2 * T.det := by
        have := congrArg Matrix.det hT₂
        rw [det_mul, det_mul, det_transpose, hT₁d] at this
        rw [← this]; ring
      rw [e] at h
      exact (hcop _ (fun h' => hudet (hpZ.dvd_of_dvd_pow h')) N).dvd_of_dvd_mul_left h
    set v : Fin (k + 3 + 1) → ℤ := Fin.cases 0 (ext3 w)
    refine back (sl T₂ hT₂s hT₂N v (⟨j.val, by omega⟩ : Fin (k + 3)).succ
        (by simpa [v, ext3] using hwj) ?_ ?_)
    · obtain ⟨c, hc⟩ := hw
      refine ⟨c, ?_⟩
      have e : v ⬝ᵥ (T₂ *ᵥ v) = (p : ℤ) * (w ⬝ᵥ (g.toMatrix *ᵥ w)) := by
        rw [show v ⬝ᵥ (T₂ *ᵥ v) = ext3 w ⬝ᵥ
            (R *ᵥ ext3 w) from orthogonalSumFin1_quad_cases u R (ext3 w)]
        simp only [dotProduct, mulVec]
        rw [sum_ext3 (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show (∑ j, R ⟨a.val, by omega⟩ j * ext3 w j) = ∑ j,
          ext3 w j * R ⟨a.val, by omega⟩ j from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _, sum_ext3 (by omega)]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        fin_cases a <;> fin_cases b <;> simp [g, Form3.toMatrix, hR₁, hs] <;> ring
      rw [e, hc]; ring
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨0, by rw [orthogonalSumFin1_column0_cases]; ring⟩
      | succ j' =>
        refine ⟨∑ i, ext3 w i * R₁ i j', ?_⟩
        rw [orthogonalSumFin1_column_cases, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hR₁]; ring
  -- `T ≅ ⟨u⟩ ⊥ ⟨v⟩ ⊥ R'`, represented by `⟨1⟩ ⊥ ⟨uv⟩ ⊥ R'`
  push Not at hRz
  obtain ⟨R₁, hR₁s, hR₁d, hv, htrR⟩ := exists_unit_pivot hp.out hp2 R hRs hRz
  set v₀ := R₁ 0 0
  set R' : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := Matrix.of fun i j => v₀ * reduced R₁ i j
  have hR₂ := oddS_conj R₁ hR₁s
  have hv0 : v₀ ≠ 0 := fun h => hv (h ▸ dvd_zero _)
  have hR's : R'ᵀ = R' := by
    ext i j
    have := congrFun (congrFun hR₁s i.succ) j.succ
    simp only [Matrix.transpose_apply] at this
    simp only [R', reduced, Matrix.transpose_apply, Matrix.of_apply, this]; ring
  have hdetR' : R'.det ≠ 0 := by
    have := congrArg Matrix.det hR₂
    rw [det_mul, det_mul, det_transpose, oddS_det, orthogonalSumFin1_det, hR₁d] at this
    intro h0
    rw [h0, mul_zero] at this
    exact hdetR (by
      have h2 : (v₀ ^ (k + 2)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hv0)
      have : (v₀ ^ (k + 2)) ^ 2 * R.det = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h2)
  have hvdet : ¬ (p : ℤ) ∣ (oddS R₁).det := by
    rw [oddS_det]; exact fun h => hv (hpZ.dvd_of_dvd_pow h)
  have hRR : LocallyRepresents (orthogonalSumFin1 v₀ R') R p :=
    htrR _ ((by rw [← hR₂]; exact locallyRepresents_of_eq 1 (by simp) p :
      LocallyRepresents (orthogonalSumFin1 v₀ R') ((oddS R₁)ᵀ * R₁ * oddS R₁) p).trans
      (locallyRepresents_conj hp.out _ rfl hvdet))
  have hu1 : LocallyRepresents !![u] !![u] p := locallyRepresents_of_eq 1 (by simp) p
  have step1 : LocallyRepresents (orthogonalSumFin1 u (orthogonalSumFin1 v₀ R'))
      (orthogonalSumFin1 u R) p := orthogonal1 hu1 hRR
  have step2 : LocallyRepresents (orthogonalSumFin1 1 (orthogonalSumFin1 (u * v₀) R'))
      (orthogonalSumFin1 u (orthogonalSumFin1 v₀ R')) p := by
    rw [orthogonalSumFin1_orthogonalSumFin1, orthogonalSumFin1_orthogonalSumFin1]
    exact orthogonal2 (rank2_one_uv hp2 hu hv) (locallyRepresents_of_eq 1 (by simp) p)
  have hM : (orthogonalSumFin1 (u * v₀) R')ᵀ = orthogonalSumFin1 (u * v₀) R' := by
    rw [orthogonalSumFin1_transpose, hR's]
  have hMd : (orthogonalSumFin1 (u * v₀) R').det ≠ 0 := by
    rw [orthogonalSumFin1_det]; exact mul_ne_zero (mul_ne_zero hu0 hv0) hdetR'
  have step3 : LocallyRepresents (orthogonalSumFin1 1 K')
      (orthogonalSumFin1 1 (orthogonalSumFin1 (u * v₀) R')) p :=
    orthogonal1 (locallyRepresents_of_eq 1 (by simp) p) (hK' _ hM hMd)
  exact back ((step3.trans step2).trans step1)

end KimKimOh.SplitOne
