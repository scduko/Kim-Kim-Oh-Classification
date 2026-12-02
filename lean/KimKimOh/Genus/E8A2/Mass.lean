import KimKimOh.Genus.E8A2.Defs
import KimKimOh.Genus.Common
import QuadFormsKB.Literature.ConwaySloane.Mass.Table6

/-!
# The mass of the genus of `E₈ ⊥ A₂`

The Conway–Sloane mass formula gives `mass(E₈ ⊥ A₂) = 1/8360755200 = 1/(|W(E₈)|·12)`
(`mass_gE8A2`), from the local symbols of `gE8A2` (`det = 3`, `gE8A2_det`):
* over `ℤ₂`, `E₈ ⊥ A₂ ≅ A ⊥ A ⊥ A ⊥ A ⊥ A`, `A = [[2, 1], [1, 2]]` (`T2ᵀ gE8A2 T2`, with four
  mutually orthogonal copies of `A₂` in `E₈`, `det T2 = -9`), so its 2-adic symbol is
  `1^{-10}_{II}`;
* over `ℤ₃`, `E₈ ⊥ A₂ ≅ ⟨2⟩⁹ ⊥ ⟨6⟩` (`T3ᵀ gE8A2 T3`, with an orthogonal frame of roots of `E₈`,
  `det T3 = 32`), so its 3-adic symbol is `1^{-9} 3^{-1}`;
* the standard mass `stdMass 10 3` is read from Table 6 (`table6_3_5`).
-/

open Matrix

namespace KimKimOh.E8A2

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass KimKimOh.Genera
open scoped Real

/-! ### Symmetry, determinant and positive definiteness -/

theorem gE8A2_symm : gE8A2.IsSymm := gE8A2_transpose

theorem gE8A2_det : gE8A2.det = 3 := by
  rw [gE8A2]; eval_det

theorem eval_gE8A2 (x : Fin 10 → ℤ) : (ofMatrixZ gE8A2).eval x =
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
      - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7)
      + 2 * (x 8 ^ 2 - x 8 * x 9 + x 9 ^ 2) := by
  rw [eval_ofMatrixZ, gE8A2]
  simp [dotProduct, mulVec, Fin.sum_univ_succ]
  ring

/-- **`E₈ ⊥ A₂` is positive definite**: the `LDLᵀ` identity of `E₈` (as in `Siegel.e8_posDef`)
plus `4(x² - xy + y²) = (2x - y)² + 3y²`. -/
theorem posDef_gE8A2 : IntQF.PosDef (ofMatrixZ gE8A2) := by
  intro x hx
  rw [eval_gE8A2]
  by_contra hle
  rw [not_lt] at hle
  have key : 840 * (2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 +
      x 6 ^ 2 + x 7 ^ 2
      - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7)
      + 2 * (x 8 ^ 2 - x 8 * x 9 + x 9 ^ 2)) =
      2 * (210 * (2 * x 7 - x 6) ^ 2 + 70 * (3 * x 6 - 2 * x 5) ^ 2 + 35 * (4 * x 5 - 3 * x 4) ^ 2
      + 21 * (5 * x 4 - 4 * x 3) ^ 2 + 14 * (6 * x 3 - 5 * x 1 - 5 * x 2) ^ 2
      + 10 * (7 * x 1 - 5 * x 2) ^ 2 + 15 * (4 * x 2 - 7 * x 0) ^ 2 + 105 * x 0 ^ 2)
      + 420 * ((2 * x 8 - x 9) ^ 2 + 3 * x 9 ^ 2) := by ring
  have h1 := sq_nonneg (2 * x 7 - x 6)
  have h2 := sq_nonneg (3 * x 6 - 2 * x 5)
  have h3 := sq_nonneg (4 * x 5 - 3 * x 4)
  have h4 := sq_nonneg (5 * x 4 - 4 * x 3)
  have h5 := sq_nonneg (6 * x 3 - 5 * x 1 - 5 * x 2)
  have h6 := sq_nonneg (7 * x 1 - 5 * x 2)
  have h7 := sq_nonneg (4 * x 2 - 7 * x 0)
  have h8 := sq_nonneg (x 0)
  have h9 := sq_nonneg (2 * x 8 - x 9)
  have h10 := sq_nonneg (x 9)
  have e1 : (2 * x 7 - x 6) ^ 2 = 0 := by linarith
  have e2 : (3 * x 6 - 2 * x 5) ^ 2 = 0 := by linarith
  have e3 : (4 * x 5 - 3 * x 4) ^ 2 = 0 := by linarith
  have e4 : (5 * x 4 - 4 * x 3) ^ 2 = 0 := by linarith
  have e5 : (6 * x 3 - 5 * x 1 - 5 * x 2) ^ 2 = 0 := by linarith
  have e6 : (7 * x 1 - 5 * x 2) ^ 2 = 0 := by linarith
  have e7 : (4 * x 2 - 7 * x 0) ^ 2 = 0 := by linarith
  have e8 : x 0 ^ 2 = 0 := by linarith
  have e9 : (2 * x 8 - x 9) ^ 2 = 0 := by linarith
  have e10 : x 9 ^ 2 = 0 := by linarith
  simp only [pow_eq_zero_iff two_ne_zero] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  apply hx
  have z2 : x 2 = 0 := by omega
  have z1 : x 1 = 0 := by omega
  have z3 : x 3 = 0 := by omega
  have z4 : x 4 = 0 := by omega
  have z5 : x 5 = 0 := by omega
  have z6 : x 6 = 0 := by omega
  have z7 : x 7 = 0 := by omega
  have z8 : x 8 = 0 := by omega
  funext i; fin_cases i <;> simp [e8, z1, z2, z3, z4, z5, z6, z7, z8, e10]

/-! ### The 2-adic symbol -/

/-- Four mutually orthogonal copies of `A = [[2, 1], [1, 2]]` in `E₈` and one in `A₂`. -/
def T2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 0, 1, 0, 0, 0, 2, 0, 0; 0, 0, -1, 1, 0, 0, 0, 3, 0, 0; 0, 1, 0, 2, 0, 0, 0, 4, 0, 0;
    0, 0, 0, 3, 0, 0, 0, 6, 0, 0; 0, 0, 0, 2, -1, 0, 0, 5, 0, 0; 0, 0, 0, 1, 0, 1, 0, 4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 3, 0, 0; 0, 0, 0, 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

theorem T2_det : ¬ (2 : ℤ) ∣ T2.det := by
  have : T2.det = -9 := by rw [T2]; eval_det
  rw [this]; decide

/-- `A ⊥ A ⊥ A ⊥ A ⊥ A`. -/
def gb : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 2, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 2]

theorem T2_g : T2ᵀ * gE8A2 * T2 = gb := by decide +kernel

/-- The block decomposition `A ⊥ A ⊥ A ⊥ A ⊥ A` over `ℤ₂`. -/
def blocks : List Cassels.DyBlock := [.ell 0, .ell 0, .ell 0, .ell 0, .ell 0]

/-- `blocks` as an integral block matrix. -/
def ib : Matrix (Fin 10) (Fin 10) ℤ := Cassels.orthSumMat !![2, 1; 1, 2]
  (Cassels.orthSumMat !![2, 1; 1, 2] (Cassels.orthSumMat !![2, 1; 1, 2]
    (Cassels.orthSumMat !![2, 1; 1, 2] (Cassels.orthSumMat !![2, 1; 1, 2]
      (0 : Matrix (Fin 0) (Fin 0) ℤ)))))

theorem ib_eq : ib = gb := by decide +kernel

theorem dyadicMatrix_blocks :
    (Cassels.dyMat blocks).submatrix (Fin.cast rfl) (Fin.cast rfl) =
    gb.map (Int.cast : ℤ → ℚ_[2]) := by
  have h : Cassels.dyMat blocks = ib.map Int.cast := by
    show Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
      (Cassels.orthSumMat _ 0)))) = _
    rw [ib, map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_zero_fin0, matrix_ell0]
    rfl
  rw [h, ib_eq]; rfl

/-- `1^{-10}_{II}`, the 2-adic symbol of `E₈ ⊥ A₂`. -/
def tau : TwoSymbol := fun k => if k = 0 then ⟨10, .minus, .II, 0⟩ else TwoFactor.trivial

theorem isTwoSymbolOf_gE8A2 : IsTwoSymbolOf (gE8A2.map (Int.cast : ℤ → ℚ_[2])) tau := by
  refine ⟨blocks, ?_, ?_, rfl, ?_, ?_⟩
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
    subst hb; simp [Cassels.DyBlock.Valid]
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
    subst hb; simp [blockExp]
  · have h := zpEquiv_of_int 2 T2 T2_det T2_g
    rw [← dyadicMatrix_blocks] at h
    exact h
  · funext k
    rcases k with _ | k
    · decide
    · have hf : List.filter (fun b => decide (blockExp b = ((k + 1 : ℕ) : ℤ))) blocks = [] := by
        simp [blocks, blockExp]; omega
      have ht : tau (k + 1) = TwoFactor.trivial := by simp [tau]
      rw [ht]
      unfold blockSymbol
      simp only [hf]
      rfl

/-! ### The 3-adic symbol -/

/-- An orthogonal frame of roots of `E₈`, and `e₈`, `e₈ + 2e₉` in `A₂`. -/
def T3 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 1, 1, 1, 1, 2, 0, 0; 0, 0, 0, 0, 2, 2, 2, 2, 0, 0; 0, 0, 0, 0, 2, 2, 2, 4, 0, 0;
    0, 0, 1, 0, 3, 3, 4, 5, 0, 0; 0, 0, 0, 0, 2, 2, 4, 4, 0, 0; 0, 1, 0, 0, 1, 2, 3, 3, 0, 0;
    0, 0, 0, 0, 0, 2, 2, 2, 0, 0; 1, 0, 0, 0, 0, 1, 1, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

theorem T3_det : ¬ (3 : ℤ) ∣ T3.det := by
  have : T3.det = 32 := by rw [T3]; eval_det
  rw [this]; decide

theorem T3_g : T3ᵀ * gE8A2 * T3 = Matrix.diagonal ![2, 2, 2, 2, 2, 2, 2, 2, 2, 6] := by
  decide +kernel

/-- The exponents. -/
def z3 : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The unit parts. -/
noncomputable def u3 : Fin 10 → ℚ_[3] := fun _ => ((2 : ℤ) : ℚ_[3])

theorem norm_u3 (i : Fin 10) : ‖u3 i‖ = 1 := norm_int_padic_eq_one 3 2 (by decide)

/-- `1^{-9} 3^{-1}`, the 3-adic symbol of `E₈ ⊥ A₂`. -/
def symbol3 : OddSymbol := fun k =>
  if k = 0 then ⟨9, .minus⟩ else if k = 1 then ⟨1, .minus⟩ else OddFactor.trivial

theorem not_isSquare_int_padic_three {d : ℤ} (h3 : ¬ ((3 : ℕ) : ℤ) ∣ d) (hd : jacobiSym d 3 = -1) :
    ¬ IsSquare (d : ℚ_[3]) := fun h => by
  have := (isSquare_int_padic_iff (p := 3) (by norm_num) h3).mp h
  rw [hd] at this; norm_num at this

theorem isOddSymbolOf_gE8A2 : IsOddSymbolOf 3 (gE8A2.map (Int.cast : ℤ → ℚ_[3])) symbol3 := by
  refine ⟨z3, u3, norm_u3, ?_, ?_⟩
  · have e : (Matrix.diagonal fun i => ((3 : ℕ) : ℚ_[3]) ^ (z3 i) * u3 i) =
        (Matrix.diagonal ![2, 2, 2, 2, 2, 2, 2, 2, 2, 6] : Matrix (Fin 10) (Fin 10) ℤ).map
          (Int.cast : ℤ → ℚ_[3]) := by
      rw [Matrix.diagonal_map (by simp)]
      congr 1; funext i; fin_cases i <;> norm_num [u3, z3]
    rw [e]
    exact zpEquiv_of_int 3 T3 T3_det T3_g
  · funext k
    rcases k with _ | _ | k
    · have hp : (∏ i : {i : Fin 10 // z3 i = 0}, u3 i) = ((512 : ℤ) : ℚ_[3]) := by
        simp only [u3, Finset.prod_const, Finset.card_univ]
        rw [Fintype.card_subtype, show (Finset.univ.filter fun i : Fin 10 => z3 i =
            0).card = 9 by decide]
        norm_num [u3]
      have hs : ¬ IsSquare ((512 : ℤ) : ℚ_[3]) :=
          not_isSquare_int_padic_three (by norm_num) (by norm_num)
      simp only [symbol3, oddSymbolOfDiag, ite_true, hp, hs, ite_false,
          OddFactor.mk.injEq, and_true]
      rw [Fintype.card_subtype]; decide
    · have hp : (∏ i : {i : Fin 10 // z3 i = 0 + 1}, u3 i) = ((2 : ℤ) : ℚ_[3]) := by
        simp only [u3, Finset.prod_const, Finset.card_univ]
        rw [Fintype.card_subtype, show (Finset.univ.filter fun i : Fin 10 => z3 i =
            0 + 1).card = 1 by decide]
        norm_num [u3]
      have hs : ¬ IsSquare ((2 : ℤ) : ℚ_[3]) :=
          not_isSquare_int_padic_three (by norm_num) (by norm_num)
      simp only [symbol3, oddSymbolOfDiag, show (0 + 1 : ℕ) ≠ 0 by omega, ite_false,
        ite_true, hp, hs,
        OddFactor.mk.injEq, and_true]
      rw [Fintype.card_subtype]; decide
    · have he : ∀ i : Fin 10, z3 i ≠ k + 1 + 1 := by
        intro i; have := (show z3 i ≤ 1 by fin_cases i <;> decide); omega
      have : IsEmpty {i : Fin 10 // z3 i = k + 1 + 1} := ⟨fun ⟨i, hi⟩ => he i hi⟩
      have hsq : IsSquare (∏ i : {i : Fin 10 // z3 i = k + 1 + 1}, u3 i) := by
        rw [Finset.univ_eq_empty, Finset.prod_empty]; exact ⟨1, (mul_one 1).symm⟩
      simp only [symbol3, oddSymbolOfDiag, show k + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 1 by omega,
        ite_false, OddFactor.trivial, hsq, ite_true, OddFactor.mk.injEq, and_true]
      symm
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨i, hi⟩ => he i hi⟩

/-! ### The mass -/

theorem pMassTwo_tau : pMassTwo tau 1 = 16384 / 23856525 := by
  have hd : diagProdTwo tau 1 = 16777216 / 23856525 := by
    simp (config :=
      { decide := true }) [diagProdTwo, halfFactor, tau, Finset.prod_range_succ, twoSpecies,
      IsBound, octane, TwoFactor.trivial, Species.diagFactor, lowerProd, Sign.toInt]
    norm_num
  have hc : crossExp (fun k => (tau k).dim) 1 = 0 := by decide
  have hII : nII tau 1 = 10 := by decide
  have hII' : nII' tau 1 = 0 := by decide
  rw [pMassTwo, hd, hc, hII, hII']; norm_num

theorem pMassOdd_symbol3 : pMassOdd 3 symbol3 2 = 282429536481 / 12225740800 * Real.sqrt 3 := by
  have hd : (∏ k ∈ Finset.range 2, (oddSpecies 3 (symbol3 k)).diagFactor 3) =
      3486784401 / 12225740800 := by
    simp [symbol3, Finset.prod_range_succ, oddSpecies, Species.diagFactor, lowerProd,
        Sign.flip, Sign.toInt]
    norm_num
  have hc : crossExp (fun k => (symbol3 k).dim) 2 = 9 := by decide
  have h3 : Real.sqrt 3 ^ 9 = 81 * Real.sqrt 3 := by
    rw [show Real.sqrt 3 ^ 9 = (Real.sqrt 3 ^ 2) ^ 4 * Real.sqrt 3 by ring,
        Real.sq_sqrt (by norm_num)]
    norm_num
  rw [pMassOdd, hd, hc]; push_cast; rw [h3]; ring

theorem standardP_2_n : (stdP 2 10 3 : ℝ) = 524288 / 722925 := by
  have h : stdP 2 10 3 = 524288 / 722925 := by
    simp [stdP, lowerProd, Finset.prod_range_succ]; norm_num
  rw [h]; norm_num

theorem standardP_3_n : (stdP 3 10 3 : ℝ) = 3486784401 / 6112870400 := by
  have h : stdP 3 10 3 = 3486784401 / 6112870400 := by
    simp [stdP, lowerProd, Finset.prod_range_succ]; norm_num
  rw [h]; norm_num

theorem primeFactors_gE8A2 : (2 * (3 : ℤ)).natAbs.primeFactors = {2, 3} := by
  rw [show (2 * (3 : ℤ)).natAbs = 2 * 3 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)]
  rfl

/-- **The mass of the genus of `E₈ ⊥ A₂` is `1/8360755200`** (Conway–Sloane mass formula). -/
theorem mass_gE8A2 : Siegel.mass (ofMatrixZ gE8A2) = 1 / 8360755200 := by
  have hsupp2 : tau.SupportedBelow 1 := fun k hk => by simp [tau, show k ≠ 0 by omega]
  have hsuppo : ∀ k, 2 ≤ k → symbol3 k = OddFactor.trivial := fun k hk => by
    simp [symbol3, show k ≠ 0 by omega, show k ≠ 1 by omega]
  rw [mass_eq_stdMass_mul_symbols_unconditional (by norm_num) gE8A2_symm posDef_gE8A2 tau 1
    isTwoSymbolOf_gE8A2 hsupp2 (fun _ => symbol3) (fun _ => 2) ?_]
  · rw [gE8A2_det, primeFactors_gE8A2, Finset.prod_insert (by decide), Finset.prod_singleton,
      ite_eq_left rfl, ite_eq_right (by norm_num), pMassTwo_tau, pMassOdd_symbol3, standardP_2_n,
          standardP_3_n,
      stdMass_table_10, show ((-1 : ℤ) ^ 5 * 3) = -3 by norm_num]
    have h := table6_3_5
    rw [show (1 / 1814400 : ℝ) * zetaD (-3) 5 / π ^ 5 *
        (16384 / 23856525 / (524288 / 722925) *
          (282429536481 / 12225740800 * Real.sqrt 3 / (3486784401 / 6112870400))) =
        (1 / 1814400 * (16384 / 23856525 / (524288 / 722925)) *
          (282429536481 / 12225740800 / (3486784401 / 6112870400)) / 3 ^ 4) *
          (zetaD (-3) 5 * 3 ^ 4 * Real.sqrt 3 / π ^ 5) by ring, h]
    norm_num
  · intro p hp _ hdvd
    rw [gE8A2_det] at hdvd
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast hdvd)
    subst hp3
    exact ⟨isOddSymbolOf_gE8A2, hsuppo⟩

end KimKimOh.E8A2
