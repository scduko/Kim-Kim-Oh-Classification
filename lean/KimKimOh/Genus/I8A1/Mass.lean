import KimKimOh.Genus.I8A1.Defs
import KimKimOh.Genus.Common
import KimKimOh.Classification.Lattices
import QuadFormsKB.Literature.ConwaySloane.Mass.Table6

/-!
# The mass of the genus of `I₈ ⊥ A₁`

The Conway–Sloane mass formula gives `mass(I₈ ⊥ A₁) = 17/185794560 = 1/20643840 + 1/23224320`
(`mass_gI8A1`), the sum of `1/|Aut|` over the classes `I₈ ⊥ A₁` (`|Aut| = 2·2⁸·8!`) and `E₇ ⊥ I₂`
(`|Aut| = 2903040·8`), from the local symbols of `gI8A1 = diag(1, 1, 1, 1, 1, 1, 1, 1, 2)`
(`det = 2`, `gI8A1_det`):
* over `ℤ₂`, `gI8A1` is its own Jordan decomposition `⟨1⟩⁸ ⊥ ⟨2⟩`, so its 2-adic symbol is
  `1^{+8}_0 2^{+1}_1`;
* no odd prime divides `det = 2`, and the standard mass `stdMass 9 2 = 1/43545600` is rational
  (`stdMass_table_9`).
-/

open Matrix

namespace KimKimOh.I8A1

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass KimKimOh.Genera GramLattice

/-! ### Symmetry, determinant and positive definiteness -/

theorem gI8A1_symm : gI8A1.IsSymm := gI8A1_transpose

theorem gI8A1_det : gI8A1.det = 2 := by
  rw [gI8A1_eq_diagonal, det_diagonal]; simp [Fin.prod_univ_succ]

/-- **`I₈ ⊥ A₁` is positive definite**: it is the Gram matrix of
`orthogonalSumFin (standardLattice 8) rootA1`. -/
theorem posDef_gI8A1 : IntQF.PosDef (ofMatrixZ gI8A1) := by
  have h := posDef_ofMatrixZ (orthogonalSumFin (standardLattice 8) rootA1)
  rwa [show (orthogonalSumFin (standardLattice 8) rootA1).gram = gI8A1 by decide] at h

/-! ### The 2-adic symbol -/

/-- The block decomposition `⟨1⟩⁸ ⊥ ⟨2⟩` over `ℤ₂`. -/
def blocks : List Cassels.DyBlock :=
  [.sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 0 1, .sq 1 1]

/-- `blocks` as an integral block matrix. -/
def ib : Matrix (Fin 9) (Fin 9) ℤ := Cassels.orthSumMat !![2 ^ 0 * 1]
  (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
    (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
      (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 0 * 1]
        (Cassels.orthSumMat !![2 ^ 0 * 1] (Cassels.orthSumMat !![2 ^ 1 * 1]
          (0 : Matrix (Fin 0) (Fin 0) ℤ)))))))))

theorem ib_eq : ib = gI8A1 := by decide +kernel

theorem dyadicMatrix_blocks :
    (Cassels.dyMat blocks).submatrix (Fin.cast rfl) (Fin.cast rfl) =
    gI8A1.map (Int.cast : ℤ → ℚ_[2]) := by
  have h : Cassels.dyMat blocks = ib.map Int.cast := by
    show Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
      (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
        (Cassels.orthSumMat _ 0)))))))) = _
    have m0 : (Cassels.DyBlock.sq 0 1).mat =
        (!![2 ^ 0 * 1] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 0 1
    have m1 : (Cassels.DyBlock.sq 1 1).mat =
        (!![2 ^ 1 * 1] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 1 1
    rw [ib, map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_zero_fin0, m0, m1]
    rfl
  rw [h, ib_eq]; rfl

/-- `1^{+8}_0 2^{+1}_1`, the 2-adic symbol of `I₈ ⊥ A₁`. -/
def tau : TwoSymbol := fun k =>
  if k = 0 then ⟨8, .plus, .I, 0⟩ else if k = 1 then ⟨1, .plus, .I, 1⟩ else TwoFactor.trivial

theorem isTwoSymbolOf_gI8A1 : IsTwoSymbolOf (gI8A1.map (Int.cast : ℤ → ℚ_[2])) tau := by
  refine ⟨blocks, ?_, ?_, rfl, ?_, ?_⟩
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        [Cassels.DyBlock.Valid]
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [blockExp]
  · exact dyadicMatrix_blocks ▸ Cassels.ZpEquiv.refl _
  · funext k
    rcases k with _ | _ | k
    · decide
    · decide
    · have hf : List.filter (fun b => decide (blockExp b = ((k + 1 + 1 : ℕ) : ℤ))) blocks = [] := by
        simp [blocks, blockExp]; omega
      have ht : tau (k + 1 + 1) = TwoFactor.trivial := by simp [tau]
      rw [ht]
      unfold blockSymbol
      simp only [hf]
      rfl

/-! ### The mass -/

theorem pMassTwo_tau : pMassTwo tau 2 = 8192 / 2835 := by
  have hd : diagProdTwo tau 2 = 256 / 2835 := by
    simp (config :=
      { decide := true }) [diagProdTwo, halfFactor, tau, Finset.prod_range_succ, twoSpecies,
      IsBound, octane, TwoFactor.trivial, Species.diagFactor, lowerProd, Sign.toInt]
    norm_num
  have hc : crossExp (fun k => (tau k).dim) 2 = 8 := by decide
  have hII : nII tau 2 = 0 := by decide
  have hII' : nII' tau 2 = 1 := by decide
  have h2 : Real.sqrt 2 ^ 8 = 16 := by
    rw [show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [pMassTwo, hd, hc, hII, hII', h2]; norm_num

theorem standardP_2_n : (stdP 2 9 2 : ℝ) = 524288 / 722925 := by
  have h : stdP 2 9 2 = 524288 / 722925 := by
    simp [stdP, lowerProd, Finset.prod_range_succ]; norm_num
  rw [h]; norm_num

theorem primeFactors_gI8A1 : (2 * (2 : ℤ)).natAbs.primeFactors = {2} := by
  rw [show (2 * (2 : ℤ)).natAbs = 2 ^ 2 by norm_num,
    Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 2)]

/-- **The mass of the genus of `I₈ ⊥ A₁` is `1/20643840 + 1/23224320`** (Conway–Sloane mass
formula). -/
theorem mass_gI8A1 : Siegel.mass (ofMatrixZ gI8A1) = 1 / 20643840 + 1 / 23224320 := by
  have hsupp2 : tau.SupportedBelow 2 := fun k hk => by
    simp [tau, show k ≠ 0 by omega, show k ≠ 1 by omega]
  rw [mass_eq_stdMass_mul_symbols_unconditional (by norm_num) gI8A1_symm posDef_gI8A1 tau 2
    isTwoSymbolOf_gI8A1 hsupp2 (fun _ => fun _ => OddFactor.trivial) (fun _ => 0) ?_]
  · rw [gI8A1_det, primeFactors_gI8A1, Finset.prod_singleton, ite_eq_left rfl, pMassTwo_tau,
      standardP_2_n,
      stdMass_table_9]
    norm_num
  · intro p hp hp2 hdvd
    rw [gI8A1_det] at hdvd
    exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hdvd)) hp2

end KimKimOh.I8A1
