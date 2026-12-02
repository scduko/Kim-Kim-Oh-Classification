import KimKimOh.Genus.A2I8.Defs
import KimKimOh.Genus.Common
import QuadFormsKB.Literature.ConwaySloane.Mass.Table6

/-!
# The mass of the genus of `A₂ ⊥ I₈`

The Conway–Sloane mass formula gives `mass(A₂ ⊥ I₈) = 11/371589120 = 1/123863040 + 1/46448640`
(`mass_gA2I8`), the sum of `1/|Aut|` over the classes `A₂ ⊥ I₈` (`|Aut| = 12·2⁸·8!`) and `E₇g ⊥ I₂`
(`|Aut| = 8·5806080`), from the local symbols of `gA2I8` (`det = 3`, `gA2I8_det`):
* over `ℤ₂`, `A₂ ⊥ I₈ ≅ ⟨1⟩⁷ ⊥ ⟨3⟩ ⊥ ⟨15⟩ ⊥ ⟨15⟩` (`T2ᵀ gA2I8 T2`, with seven unit vectors of `I₈`
  and `e₁ + e₂`, `3e₀ + e₁ + e₂`, `e₀ + 2e₁ - 3e₂`, `det T2 = 15`), and `15 ≡ 7 (mod 8)`, so its
  2-adic symbol is `1^{-10}_0` (`zpEquiv_diagonal_two`);
* over `ℤ₃`, `A₂ ⊥ I₈ ≅ ⟨2⟩ ⊥ ⟨1⟩⁸ ⊥ ⟨6⟩` (`T3ᵀ gA2I8 T3`, with `e₀`, the unit vectors of `I₈` and
  `e₀ + 2e₁`, `det T3 = 2`), so its 3-adic symbol is `1^{-9} 3^{-1}`;
* the standard mass `stdMass 10 3` is read from Table 6 (`table6_3_5`:
  `ζ_{-3}(5)·3⁴·√3/π⁵ = 11/24`).

The local data and the mass are recomputed in `scripts/classification/oh7/mass_a2i7_a2i8.py`.
-/

open Matrix

namespace KimKimOh.A2I8

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass KimKimOh.Genera GramLattice
open scoped Real

/-! ### Symmetry, determinant and positive definiteness -/

theorem gA2I8_symm : gA2I8.IsSymm := gA2I8_transpose

theorem gA2I8_det : gA2I8.det = 3 := by
  rw [gA2I8]; eval_det

/-- **`A₂ ⊥ I₈` is positive definite**: it is the Gram matrix of
`orthogonalSumFin rootA2 (standardLattice 8)`. -/
theorem posDef_gA2I8 : IntQF.PosDef (ofMatrixZ gA2I8) := by
  have h := posDef_ofMatrixZ (orthogonalSumFin rootA2 (standardLattice 8))
  rwa [show (orthogonalSumFin rootA2 (standardLattice 8)).gram = gA2I8 by decide] at h

/-! ### The 2-adic symbol -/

/-- Seven unit vectors of `I₈`, then `e₁ + e₂`, `3e₀ + e₁ + e₂`, `e₀ + 2e₁ - 3e₂`. -/
def T2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 3, 1; 0, 0, 0, 0, 0, 0, 0, 1, 1, 2; 0, 0, 0, 0, 0, 0, 0, 1, 1, -3;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem T2_det : ¬ (2 : ℤ) ∣ T2.det := by
  have : T2.det = 15 := by rw [T2]; eval_det
  rw [this]; decide

theorem T2_g : T2ᵀ * gA2I8 * T2 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, 3, 15, 15] := by
  decide +kernel

/-- The block decomposition `⟨1⟩⁷ ⊥ ⟨3⟩ ⊥ ⟨7⟩ ⊥ ⟨7⟩` over `ℤ₂`. -/
def blocks : List Cassels.DyBlock :=
  [.sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 3, .sq 0 7, .sq 0 7]

/-- `blocks` as an integral block matrix. -/
def ib : Matrix (Fin 10) (Fin 10) ℤ := Cassels.orthSumMat !![2 ^ 0 * 1]
  (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
    (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
      (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
        (Cassels.orthSumMat !![2 ^ 0 * 3] (Cassels.orthSumMat !![2 ^ 0 * 7]
          (Cassels.orthSumMat !![2 ^ 0 * 7] (0 : Matrix (Fin 0) (Fin 0) ℤ))))))))))

theorem ib_eq : ib = Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, 3, 7, 7] := by decide +kernel

theorem dyadicMatrix_blocks :
    (Cassels.dyMat blocks).submatrix (Fin.cast rfl) (Fin.cast rfl) =
      (Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, 3, 7, 7]).map (Int.cast : ℤ → ℚ_[2]) := by
  have h : Cassels.dyMat blocks = ib.map Int.cast := by
    show Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
      (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
        (Cassels.orthSumMat _ (Cassels.orthSumMat _ 0))))))))) = _
    have m1 : (Cassels.DyBlock.sq 0 1).mat =
        (!![2 ^ 0 * 1] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 0 1
    have m3 : (Cassels.DyBlock.sq 0 3).mat =
        (!![2 ^ 0 * 3] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 0 3
    have m7 : (Cassels.DyBlock.sq 0 7).mat =
        (!![2 ^ 0 * 7] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 0 7
    rw [ib, map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_zero_fin0,
      m1, m3, m7]
    rfl
  rw [h, ib_eq]; rfl

/-- `1^{-10}_0`, the 2-adic symbol of `A₂ ⊥ I₈`. -/
def tau : TwoSymbol := fun k => if k = 0 then ⟨10, .minus, .I, 0⟩ else TwoFactor.trivial

theorem isTwoSymbolOf_gA2I8 : IsTwoSymbolOf (gA2I8.map (Int.cast : ℤ → ℚ_[2])) tau := by
  refine ⟨blocks, ?_, ?_, rfl, ?_, ?_⟩
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Cassels.DyBlock.Valid]
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [blockExp]
  · have h := (zpEquiv_of_int 2 T2 T2_det T2_g).trans
      (zpEquiv_diagonal_two ![1, 1, 1, 1, 1, 1, 1, 3, 15, 15]
          ![1, 1, 1, 1, 1, 1, 1, 3, 7, 7] fun i => by
        fin_cases i
        · exact ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 3, 3, 0, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 15, 7, -1, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 15, 7, -1, by decide, by decide, by decide, by decide⟩)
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

/-- `e₀`, the unit vectors of `I₈`, and `e₀ + 2e₁`. -/
def T3 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 2; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

theorem T3_det : ¬ (3 : ℤ) ∣ T3.det := by
  have : T3.det = 2 := by rw [T3]; eval_det
  rw [this]; decide

theorem T3_g : T3ᵀ * gA2I8 * T3 = Matrix.diagonal ![2, 1, 1, 1, 1, 1, 1, 1, 1, 6] := by
  decide +kernel

/-- The exponents. -/
def z3 : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The unit parts, as integers. -/
def v3 : Fin 10 → ℤ := ![2, 1, 1, 1, 1, 1, 1, 1, 1, 2]

/-- The unit parts. -/
noncomputable def u3 : Fin 10 → ℚ_[3] := fun i => ((v3 i : ℤ) : ℚ_[3])

theorem norm_u3 (i : Fin 10) : ‖u3 i‖ = 1 :=
  norm_int_padic_eq_one 3 (v3 i) (by fin_cases i <;> decide)

/-- `1^{-9} 3^{-1}`, the 3-adic symbol of `A₂ ⊥ I₈`. -/
def symbol3 : OddSymbol := fun k =>
  if k = 0 then ⟨9, .minus⟩ else if k = 1 then ⟨1, .minus⟩ else OddFactor.trivial

theorem not_isSquare_int_padic_three {d : ℤ} (h3 : ¬ ((3 : ℕ) : ℤ) ∣ d) (hd : jacobiSym d 3 = -1) :
    ¬ IsSquare (d : ℚ_[3]) := fun h => by
  have := (isSquare_int_padic_iff (p := 3) (by norm_num) h3).mp h
  rw [hd] at this; norm_num at this

/-- The product of the unit parts at the scale `3ᵏ`. -/
theorem prod_u3 (k : ℕ) :
    (∏ i : {i : Fin 10 // z3 i = k}, u3 i) =
      ((∏ i ∈ Finset.univ.filter (fun i => z3 i = k), v3 i : ℤ) : ℚ_[3]) := by
  rw [Int.cast_prod]
  exact (Finset.prod_subtype _ (fun x => by simp) _).symm

theorem isOddSymbolOf_gA2I8 : IsOddSymbolOf 3 (gA2I8.map (Int.cast : ℤ → ℚ_[3])) symbol3 := by
  refine ⟨z3, u3, norm_u3, ?_, ?_⟩
  · have e : (Matrix.diagonal fun i => ((3 : ℕ) : ℚ_[3]) ^ (z3 i) * u3 i) =
        (Matrix.diagonal ![2, 1, 1, 1, 1, 1, 1, 1, 1, 6] : Matrix (Fin 10) (Fin 10) ℤ).map
          (Int.cast : ℤ → ℚ_[3]) := by
      rw [Matrix.diagonal_map (by simp)]
      congr 1; funext i; fin_cases i <;> norm_num [u3, v3, z3]
    rw [e]
    exact zpEquiv_of_int 3 T3 T3_det T3_g
  · funext k
    rcases k with _ | _ | k
    · have hp : (∏ i : {i : Fin 10 // z3 i = 0}, u3 i) = ((2 : ℤ) : ℚ_[3]) := by
        rw [prod_u3]; rfl
      have hs : ¬ IsSquare ((2 : ℤ) : ℚ_[3]) :=
          not_isSquare_int_padic_three (by norm_num) (by norm_num)
      simp only [symbol3, oddSymbolOfDiag, ite_true, hp, hs, ite_false,
          OddFactor.mk.injEq, and_true]
      rw [Fintype.card_subtype]; decide
    · have hp : (∏ i : {i : Fin 10 // z3 i = 0 + 1}, u3 i) = ((2 : ℤ) : ℚ_[3]) := by
        rw [prod_u3]; rfl
      have hs : ¬ IsSquare ((2 : ℤ) : ℚ_[3]) :=
          not_isSquare_int_padic_three (by norm_num) (by norm_num)
      simp only [symbol3, oddSymbolOfDiag, show (0 + 1 : ℕ) ≠ 0 by omega, ite_false,
        ite_true, hp, hs,
        OddFactor.mk.injEq, and_true]
      rw [Fintype.card_subtype]; decide
    · have he : ∀ i : Fin 10, z3 i ≠ k + 1 + 1 := by
        intro i; have := (show z3 i ≤ 1 by fin_cases i <;> decide); omega
      have hsq : IsSquare (∏ i : {i : Fin 10 // z3 i = k + 1 + 1}, u3 i) := by
        have : IsEmpty {i : Fin 10 // z3 i = k + 1 + 1} := ⟨fun ⟨i, hi⟩ => he i hi⟩
        rw [Finset.univ_eq_empty, Finset.prod_empty]; exact ⟨1, (mul_one 1).symm⟩
      simp only [symbol3, oddSymbolOfDiag, show k + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 1 by omega,
        ite_false, OddFactor.trivial, hsq, ite_true, OddFactor.mk.injEq, and_true]
      symm
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨i, hi⟩ => he i hi⟩

/-! ### The mass -/

theorem pMassTwo_tau : pMassTwo tau 1 = 8192 / 48195 := by
  have hd : diagProdTwo tau 1 = 8192 / 48195 := by
    simp (config :=
      { decide := true }) [diagProdTwo, halfFactor, tau, Finset.prod_range_succ, twoSpecies,
      IsBound, octane, TwoFactor.trivial, Species.diagFactor, lowerProd, Sign.toInt]
    norm_num
  have hc : crossExp (fun k => (tau k).dim) 1 = 0 := by decide
  have hII : nII tau 1 = 0 := by decide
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

theorem primeFactors_gA2I8 : (2 * (3 : ℤ)).natAbs.primeFactors = {2, 3} := by
  rw [show (2 * (3 : ℤ)).natAbs = 2 * 3 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)]
  rfl

/-- **The mass of the genus of `A₂ ⊥ I₈` is `1/123863040 + 1/46448640`** (Conway–Sloane mass
formula). -/
theorem mass_gA2I8 : Siegel.mass (ofMatrixZ gA2I8) = 1 / 123863040 + 1 / 46448640 := by
  have hsupp2 : tau.SupportedBelow 1 := fun k hk => by simp [tau, show k ≠ 0 by omega]
  have hsuppo : ∀ k, 2 ≤ k → symbol3 k = OddFactor.trivial := fun k hk => by
    simp [symbol3, show k ≠ 0 by omega, show k ≠ 1 by omega]
  rw [mass_eq_stdMass_mul_symbols_unconditional (by norm_num) gA2I8_symm posDef_gA2I8 tau 1
    isTwoSymbolOf_gA2I8 hsupp2 (fun _ => symbol3) (fun _ => 2) ?_]
  · rw [gA2I8_det, primeFactors_gA2I8, Finset.prod_insert (by decide), Finset.prod_singleton,
      ite_eq_left rfl, ite_eq_right (by norm_num), pMassTwo_tau, pMassOdd_symbol3, standardP_2_n,
          standardP_3_n,
      stdMass_table_10, show ((-1 : ℤ) ^ 5 * 3) = -3 by norm_num]
    have h := table6_3_5
    rw [show (1 / 1814400 : ℝ) * zetaD (-3) 5 / π ^ 5 *
        (8192 / 48195 / (524288 / 722925) *
          (282429536481 / 12225740800 * Real.sqrt 3 / (3486784401 / 6112870400))) =
        (1 / 1814400 * (8192 / 48195 / (524288 / 722925)) *
          (282429536481 / 12225740800 / (3486784401 / 6112870400)) / 3 ^ 4) *
          (zetaD (-3) 5 * 3 ^ 4 * Real.sqrt 3 / π ^ 5) by ring, h]
    norm_num
  · intro p hp _ hdvd
    rw [gA2I8_det] at hdvd
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast hdvd)
    subst hp3
    exact ⟨isOddSymbolOf_gA2I8, hsuppo⟩

end KimKimOh.A2I8
