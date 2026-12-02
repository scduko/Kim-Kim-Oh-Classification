import KimKimOh.Genus.E6I2.Defs
import KimKimOh.Genus.Common
import QuadFormsKB.Literature.ConwaySloane.Mass.Table6

/-!
# The mass of the genus of `⟨3⟩ ⊥ I₇`

The Conway–Sloane mass formula gives `mass(⟨3⟩ ⊥ I₇) = 23/11612160 = 1/829440 + 1/1290240`
(`mass_g3I7`), the sum of `1/|Aut|` over the classes `E₆ ⊥ I₂` (`|Aut| = 103680·8`) and `⟨3⟩ ⊥ I₇`
(`|Aut| = 2·2⁷·7!`), from the local symbols of `g3I7 = diag(3, 1, 1, 1, 1, 1, 1, 1)` (`g3I7_eq`,
`det = 3`, `g3I7_det`):
* over `ℤ₂`, `⟨3⟩ ⊥ I₇` is the diagonal form `⟨3⟩ ⊥ ⟨1⟩⁷`, and `3 ≡ 3 (mod 8)`, `3 + 7 ≡ 2 (mod 8)`,
  so its 2-adic symbol is `1^{-8}_2`;
* over `ℤ₃`, `⟨3⟩ ⊥ I₇ = ⟨1⟩⁷ ⊥ 3⟨1⟩`, so its 3-adic symbol is `1^{+7} 3^{+1}`;
* the standard mass `stdMass 8 3 = ζ_3(4)/(30240 π⁴)` (`stdMass_table_8`) is read from Table 6
  (`table6_3_4`: `ζ_3(4)·3³·√3/π⁴ = 23/48`).
-/

open Matrix

namespace KimKimOh.E6I2

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass KimKimOh.Genera GramLattice
open scoped Real

/-! ### Symmetry, determinant and positive definiteness -/

/-- `⟨3⟩ ⊥ I₇` is the diagonal form `diag(3, 1, 1, 1, 1, 1, 1, 1)`. -/
theorem g3I7_eq : g3I7 = Matrix.diagonal ![3, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel

theorem g3I7_symm : g3I7.IsSymm := sumI_symm (by decide)

theorem g3I7_det : g3I7.det = 3 := by
  rw [g3I7_eq, Matrix.det_diagonal]; decide

/-- **`⟨3⟩ ⊥ I₇` is positive definite**: it is the Gram matrix of
`orthogonalSumFin (diagonalLatticeFin ![3]) (standardLattice 7)`. -/
theorem posDef_g3I7 : IntQF.PosDef (ofMatrixZ g3I7) := by
  have h := posDef_ofMatrixZ (orthogonalSumFin (diagonalLatticeFin ![3]) (standardLattice 7))
  rwa [show (orthogonalSumFin (diagonalLatticeFin ![3]) (standardLattice 7)).gram =
      g3I7 by decide +kernel] at h

/-! ### The 2-adic symbol -/

/-- The block decomposition `⟨3⟩ ⊥ ⟨1⟩⁷` over `ℤ₂`. -/
def blocks : List Cassels.DyBlock :=
  [.sq 0 3, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1]

/-- `blocks` as an integral block matrix. -/
def ib : Matrix (Fin (1 + 7)) (Fin (1 + 7)) ℤ := Cassels.orthSumMat !![2 ^ 0 * 3]
  (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
    (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
      (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
        (Cassels.orthSumMat !![2 ^ 0 * 1] (0 : Matrix (Fin 0) (Fin 0) ℤ))))))))

theorem ib_eq : ib = g3I7 := by decide +kernel

theorem dyadicMatrix_blocks :
    ((Cassels.dyMat blocks).submatrix (Fin.cast rfl) (Fin.cast rfl) :
      Matrix (Fin (1 + 7)) (Fin (1 + 7)) ℚ_[2]) = g3I7.map (Int.cast : ℤ → ℚ_[2]) := by
  have h : Cassels.dyMat blocks = ib.map Int.cast := by
    show Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
      (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
        0))))))) = _
    have m1 : (Cassels.DyBlock.sq 0 1).mat =
        (!![2 ^ 0 * 1] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 0 1
    have m3 : (Cassels.DyBlock.sq 0 3).mat =
        (!![2 ^ 0 * 3] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 0 3
    rw [ib, map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_zero_fin0, m1, m3]
    rfl
  rw [h, ib_eq]; rfl

/-- `1^{-8}_2`, the 2-adic symbol of `⟨3⟩ ⊥ I₇`. -/
def tau : TwoSymbol := fun k => if k = 0 then ⟨8, .minus, .I, 2⟩ else TwoFactor.trivial

theorem isTwoSymbolOf_g3I7 : IsTwoSymbolOf (g3I7.map (Int.cast : ℤ → ℚ_[2])) tau := by
  refine ⟨blocks, ?_, ?_, rfl, ?_, ?_⟩
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Cassels.DyBlock.Valid]
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [blockExp]
  · rw [dyadicMatrix_blocks]
    exact Cassels.ZpEquiv.refl _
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

/-- The exponents. -/
def z3 : Fin (1 + 7) → ℕ := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- The unit parts. -/
noncomputable def u3 : Fin (1 + 7) → ℚ_[3] := fun _ => 1

theorem norm_u3 (i : Fin (1 + 7)) : ‖u3 i‖ = 1 := norm_one

theorem diagonal_z3_u3 :
    (Matrix.diagonal fun i => ((3 : ℕ) : ℚ_[3]) ^ (z3 i) * u3 i) =
    g3I7.map (Int.cast : ℤ → ℚ_[3]) := by
  rw [g3I7_eq, Matrix.diagonal_map (by simp)]
  congr 1; funext i; fin_cases i <;> norm_num [u3, z3]

theorem isSquare_prod_u3 (k : ℕ) : IsSquare (∏ i : {i : Fin (1 + 7) // z3 i = k}, u3 i) := by
  simp only [u3, Finset.prod_const_one]; exact ⟨1, (mul_one 1).symm⟩

/-- `1^{+7} 3^{+1}`, the 3-adic symbol of `⟨3⟩ ⊥ I₇`. -/
def symbol3 : OddSymbol := fun k =>
  if k = 0 then ⟨7, .plus⟩ else if k = 1 then ⟨1, .plus⟩ else OddFactor.trivial

theorem isOddSymbolOf_g3I7 : IsOddSymbolOf 3 (g3I7.map (Int.cast : ℤ → ℚ_[3])) symbol3 := by
  refine ⟨z3, u3, norm_u3, ?_, ?_⟩
  · rw [diagonal_z3_u3]
    exact Cassels.ZpEquiv.refl _
  · funext k
    rcases k with _ | _ | k
    · simp only [symbol3, oddSymbolOfDiag, ite_true, isSquare_prod_u3, OddFactor.mk.injEq, and_true]
      rw [Fintype.card_subtype]; decide
    · simp only [symbol3, oddSymbolOfDiag, show (0 + 1 : ℕ) ≠ 0 by omega, ite_false, ite_true,
        isSquare_prod_u3, OddFactor.mk.injEq, and_true]
      rw [Fintype.card_subtype]; decide
    · have hz : ∀ i, z3 i ≤ 1 := by decide
      have he : ∀ i, z3 i ≠ k + 1 + 1 := fun i => by have := hz i; omega
      simp only [symbol3, oddSymbolOfDiag, show k + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 1 by omega,
        ite_false, OddFactor.trivial, isSquare_prod_u3, ite_true, OddFactor.mk.injEq, and_true]
      symm
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨i, hi⟩ => he i hi⟩

/-! ### The mass -/

theorem pMassTwo_tau : pMassTwo tau 1 = 512 / 2835 := by
  have hd : diagProdTwo tau 1 = 512 / 2835 := by
    simp (config :=
      { decide := true }) [diagProdTwo, halfFactor, tau, Finset.prod_range_succ, twoSpecies,
      IsBound, octane, TwoFactor.trivial, Species.diagFactor, lowerProd, Sign.toInt]
    norm_num
  have hc : crossExp (fun k => (tau k).dim) 1 = 0 := by decide
  have hII : nII tau 1 = 0 := by decide
  have hII' : nII' tau 1 = 0 := by decide
  rw [pMassTwo, hd, hc, hII, hII']; norm_num

theorem pMassOdd_symbol3 : pMassOdd 3 symbol3 2 = 14348907 / 1863680 * Real.sqrt 3 := by
  have hd : (∏ k ∈ Finset.range 2, (oddSpecies 3 (symbol3 k)).diagFactor 3) = 531441 / 1863680 := by
    simp [symbol3, Finset.prod_range_succ, oddSpecies, Species.diagFactor, lowerProd,
        Sign.flip, Sign.toInt]
    norm_num
  have hc : crossExp (fun k => (symbol3 k).dim) 2 = 7 := by decide
  have h3 : Real.sqrt 3 ^ 7 = 27 * Real.sqrt 3 := by
    rw [show Real.sqrt 3 ^ 7 = (Real.sqrt 3 ^ 2) ^ 3 * Real.sqrt 3 by ring,
        Real.sq_sqrt (by norm_num)]
    norm_num
  rw [pMassOdd, hd, hc]; push_cast; rw [h3]; ring

theorem standardP_2_n : (stdP 2 (1 + 7) 3 : ℝ) = 2048 / 2835 := by
  have h : stdP 2 (1 + 7) 3 = 2048 / 2835 := by
    simp [stdP, lowerProd, Finset.prod_range_succ]; norm_num
  rw [h]; norm_num

theorem standardP_3_n : (stdP 3 (1 + 7) 3 : ℝ) = 531441 / 931840 := by
  have h : stdP 3 (1 + 7) 3 = 531441 / 931840 := by
    simp [stdP, lowerProd, Finset.prod_range_succ]; norm_num
  rw [h]; norm_num

theorem primeFactors_g3I7 : (2 * (3 : ℤ)).natAbs.primeFactors = {2, 3} := by
  rw [show (2 * (3 : ℤ)).natAbs = 2 * 3 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)]
  rfl

/-- **The mass of the genus of `⟨3⟩ ⊥ I₇` is `1/829440 + 1/1290240`** (Conway–Sloane mass
formula). -/
theorem mass_g3I7 : Siegel.mass (ofMatrixZ g3I7) = 1 / 829440 + 1 / 1290240 := by
  have hsupp2 : tau.SupportedBelow 1 := fun k hk => by simp [tau, show k ≠ 0 by omega]
  have hsuppo : ∀ k, 2 ≤ k → symbol3 k = OddFactor.trivial := fun k hk => by
    simp [symbol3, show k ≠ 0 by omega, show k ≠ 1 by omega]
  rw [mass_eq_stdMass_mul_symbols_unconditional (by norm_num) g3I7_symm posDef_g3I7 tau 1
    isTwoSymbolOf_g3I7 hsupp2 (fun _ => symbol3) (fun _ => 2) ?_]
  · rw [g3I7_det, primeFactors_g3I7, Finset.prod_insert (by decide), Finset.prod_singleton,
      ite_eq_left rfl, ite_eq_right (by norm_num), pMassTwo_tau, pMassOdd_symbol3, standardP_2_n,
          standardP_3_n,
      show stdMass (1 + 7) 3 = stdMass 8 3 from rfl, stdMass_table_8,
      show ((-1 : ℤ) ^ 4 * 3) = 3 by norm_num]
    linear_combination (1 / 241920 : ℝ) * table6_3_4
  · intro p hp _ hdvd
    rw [g3I7_det] at hdvd
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast hdvd)
    subst hp3
    exact ⟨isOddSymbolOf_g3I7, hsuppo⟩

end KimKimOh.E6I2
