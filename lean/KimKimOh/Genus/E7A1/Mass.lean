import KimKimOh.Genus.E7A1.Defs
import KimKimOh.Genus.Common
import KimKimOh.Classification.LatticesE
import QuadFormsKB.Literature.ConwaySloane.Mass.Table6

/-!
# The mass of the genus of `E₇ ⊥ A₁`

The Conway–Sloane mass formula gives `mass(E₇ ⊥ A₁) = 1/5806080 = 1/(|W(E₇)|·2)`
(`mass_gE7A1`), from the local symbols of `gE7A1` (`det = 4`, `gE7A1_det`):
* over `ℤ₂`, `E₇ ⊥ A₁ ≅ A ⊥ A ⊥ A ⊥ ⟨6⟩ ⊥ ⟨2⟩`, `A = [[2, 1], [1, 2]]` (`T2ᵀ gE7A1 T2`, with three
  mutually orthogonal copies of `A₂` in `E₇` and a vector of norm 6 orthogonal to them,
  `det T2 = 9`), so its 2-adic symbol is `1^{-6}_{II} 2^{-2}_4`;
* no odd prime divides `det = 4`;
* the standard mass `stdMass 8 4` needs `ζ_4(4) = ζ_1(4) = π⁴/96` (`zetaD_four_mul`,
  `zetaD_one_four`).
-/

open Matrix

namespace KimKimOh.E7A1

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass KimKimOh.Genera GramLattice
open scoped Real

/-! ### Symmetry, determinant and positive definiteness -/

theorem gE7A1_symm : gE7A1.IsSymm := gE7A1_transpose

theorem gE7A1_det : gE7A1.det = 4 := by
  rw [gE7A1]; eval_det

/-- **`E₇ ⊥ A₁` is positive definite**: it is the Gram matrix of `orthogonalSumFin rootE7 rootA1`.
-/
theorem posDef_gE7A1 : IntQF.PosDef (ofMatrixZ gE7A1) := by
  have h := posDef_ofMatrixZ (orthogonalSumFin rootE7 rootA1)
  rwa [show (orthogonalSumFin rootE7 rootA1).gram = gE7A1 by decide] at h

/-! ### The 2-adic symbol -/

/-- Three mutually orthogonal copies of `A = [[2, 1], [1, 2]]` in `E₇`, a vector of norm 6 in `E₇`
orthogonal to them, and the basis vector of `A₁`. -/
def T2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 0, 1, 0, 0, 2, 0; 0, 0, -1, 1, 0, 0, 3, 0; 0, 1, 0, 2, 0, 0, 4, 0;
    0, 0, 0, 3, 0, 0, 6, 0;
    0, 0, 0, 2, -1, 0, 5, 0; 0, 0, 0, 1, 0, 1, 4, 0; 0, 0, 0, 0, 0, 0, 3, 0; 0, 0, 0, 0, 0, 0, 0, 1]

theorem T2_det : ¬ (2 : ℤ) ∣ T2.det := by
  have : T2.det = 9 := by rw [T2]; eval_det
  rw [this]; decide

/-- `A ⊥ A ⊥ A ⊥ ⟨6⟩ ⊥ ⟨2⟩`. -/
def gb : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 1, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0, 0; 0, 0, 2, 1, 0, 0, 0, 0; 0, 0, 1, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 2, 1, 0, 0; 0, 0, 0, 0, 1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 6, 0; 0, 0, 0, 0, 0, 0, 0, 2]

theorem T2_g : T2ᵀ * gE7A1 * T2 = gb := by decide +kernel

/-- The block decomposition `A ⊥ A ⊥ A ⊥ ⟨2·3⟩ ⊥ ⟨2·1⟩` over `ℤ₂`. -/
def blocks : List Cassels.DyBlock := [.ell 0, .ell 0, .ell 0, .sq 1 3, .sq 1 1]

/-- `blocks` as an integral block matrix. -/
def ib : Matrix (Fin 8) (Fin 8) ℤ := Cassels.orthSumMat !![2, 1; 1, 2]
  (Cassels.orthSumMat !![2, 1; 1, 2] (Cassels.orthSumMat !![2, 1; 1, 2]
    (Cassels.orthSumMat !![2 ^ 1 * 3] (Cassels.orthSumMat !![2 ^ 1 * 1]
      (0 : Matrix (Fin 0) (Fin 0) ℤ)))))

theorem ib_eq : ib = gb := by decide +kernel

theorem dyadicMatrix_blocks :
    (Cassels.dyMat blocks).submatrix (Fin.cast rfl) (Fin.cast rfl) =
    gb.map (Int.cast : ℤ → ℚ_[2]) := by
  have h : Cassels.dyMat blocks = ib.map Int.cast := by
    show Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _ (Cassels.orthSumMat _
      (Cassels.orthSumMat _ 0)))) = _
    have m3 : (Cassels.DyBlock.sq 1 3).mat =
        (!![2 ^ 1 * 3] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 1 3
    have m1 : (Cassels.DyBlock.sq 1 1).mat =
        (!![2 ^ 1 * 1] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :=
      matrix_sq 1 1
    rw [ib, map_orthogonalSumMatrix, map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_orthogonalSumMatrix, map_orthogonalSumMatrix,
      map_zero_fin0, matrix_ell0, m3, m1]
    rfl
  rw [h, ib_eq]; rfl

/-- `1^{-6}_{II} 2^{-2}_4`, the 2-adic symbol of `E₇ ⊥ A₁`. -/
def tau : TwoSymbol := fun k =>
  if k = 0 then ⟨6, .minus, .II, 0⟩ else if k = 1 then ⟨2, .minus, .I, 4⟩ else TwoFactor.trivial

theorem isTwoSymbolOf_gE7A1 : IsTwoSymbolOf (gE7A1.map (Int.cast : ℤ → ℚ_[2])) tau := by
  refine ⟨blocks, ?_, ?_, rfl, ?_, ?_⟩
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [Cassels.DyBlock.Valid]
  · intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [blockExp]
  · have h := zpEquiv_of_int 2 T2 T2_det T2_g
    rw [← dyadicMatrix_blocks] at h
    exact h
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

theorem pMassTwo_tau : pMassTwo tau 2 = 1024 / 2835 := by
  have hd : diagProdTwo tau 2 = 1024 / 2835 := by
    simp (config :=
      { decide := true }) [diagProdTwo, halfFactor, tau, Finset.prod_range_succ, twoSpecies,
      IsBound, octane, TwoFactor.trivial, Species.diagFactor, lowerProd, Sign.toInt]
    norm_num
  have hc : crossExp (fun k => (tau k).dim) 2 = 12 := by decide
  have hII : nII tau 2 = 6 := by decide
  have hII' : nII' tau 2 = 0 := by decide
  have h2 : Real.sqrt 2 ^ 12 = 64 := by
    rw [show Real.sqrt 2 ^ 12 = (Real.sqrt 2 ^ 2) ^ 6 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [pMassTwo, hd, hc, hII, hII', h2]; norm_num

theorem standardP_2_n : (stdP 2 8 4 : ℝ) = 2048 / 2835 := by
  have h : stdP 2 8 4 = 2048 / 2835 := by simp [stdP, lowerProd, Finset.prod_range_succ]; norm_num
  rw [h]; norm_num

theorem primeFactors_gE7A1 : (2 * (4 : ℤ)).natAbs.primeFactors = {2} := by
  rw [show (2 * (4 : ℤ)).natAbs = 2 ^ 3 by norm_num,
    Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 2)]

/-- `ζ_4(4) = ζ_1(4) = π⁴/96` (Conway–Sloane (14) and §1). -/
theorem zetaD_four_four : zetaD 4 4 = π ^ 4 / 96 := by
  rw [show (4 : ℤ) = 4 * 1 by norm_num, zetaD_four_mul (D := 1) (s := 4) one_ne_zero (by norm_num),
    zetaD_one_four]

/-- **The mass of the genus of `E₇ ⊥ A₁` is `1/5806080`** (Conway–Sloane mass formula). -/
theorem mass_gE7A1 : Siegel.mass (ofMatrixZ gE7A1) = 1 / 5806080 := by
  have hsupp2 : tau.SupportedBelow 2 := fun k hk => by
    simp [tau, show k ≠ 0 by omega, show k ≠ 1 by omega]
  rw [mass_eq_stdMass_mul_symbols_unconditional (by norm_num) gE7A1_symm posDef_gE7A1 tau 2
    isTwoSymbolOf_gE7A1 hsupp2 (fun _ => fun _ => OddFactor.trivial) (fun _ => 0) ?_]
  · rw [gE7A1_det, primeFactors_gE7A1, Finset.prod_singleton, ite_eq_left rfl, pMassTwo_tau,
      standardP_2_n,
      stdMass_table_8, show ((-1 : ℤ) ^ 4 * 4) = 4 by norm_num, zetaD_four_four]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  · intro p hp hp2 hdvd
    rw [gE7A1_det] at hdvd
    have h : p ∣ 4 := by exact_mod_cast hdvd
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at h
    exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)) hp2

end KimKimOh.E7A1
