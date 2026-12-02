import KimKimOh.Genus.I8A1.Mass
import KimKimOh.Classification.LatticesE
import KimKimOh.Genus.E7A1.Aut
import KimKimOh.Bridge.Transfer
import QuadFormsKB.Siegel.NeighborGenus

/-!
# The genus of `I₈ ⊥ A₁`: two classes

`I₈ ⊥ A₁`, with Gram matrix `gI8A1 = diag(1, 1, 1, 1, 1, 1, 1, 1, 2)`, and `E₇ ⊥ I₂`, with Gram
matrix `sumI G7 2` (`G7 = Classification.Sufficiency7.G7` the Cartan matrix of `E₇`).

* The Conway–Sloane mass formula gives `mass(I₈ ⊥ A₁) = 1/20643840 + 1/23224320` (`mass_gI8A1`).
* `|Aut(I₈ ⊥ A₁)| = 2⁸·8!·2 = 20643840` (`card_aut_sumI`, for `A₁ ⊥ I₈` and a rotation of
  the coordinates) and `|Aut(E₇ ⊥ I₂)| = 2²·2!·|Aut E₇| ≤ 23224320` (`E7A1.card_aut_G7_le`).
* `I₈ ⊥ A₁` and `E₇ ⊥ I₂` are in one genus (`sameGenus_E7I2`): integral matrices `A₂`, `A₃` with
  `A₂ᵀ (I₈ ⊥ A₁) A₂ = 4 (E₇ ⊥ I₂)` and `A₃ᵀ (I₈ ⊥ A₁) A₃ = 9 (E₇ ⊥ I₂)`, together with inverses up
  to `4` and `9`, give the equivalences over every `ℤ_p` (`p ≠ 2` from `A₂`, `p = 2` from `A₃`) and
  over `ℝ` (`isometricGL_of_scaled`). `A₂` and `A₃` come from a 2-neighbour and a 3-neighbour of
  `I₈ ⊥ A₁` isometric to `E₇ ⊥ I₂` (`scripts/classification/oh6/i8a1_genus.py`).
* `I₈ ⊥ A₁ ≇ E₇ ⊥ I₂`: the vectors of norm `1` of `E₇ ⊥ I₂` lie in its `I₂` (`norm_one_vectors`),
  so three orthogonal unit vectors of `I₈ ⊥ A₁` would map to vectors of `I₂` whose sum has norm `3`,
  not a sum of two squares (`not_intEquiv_E7I2`).
* The mass is at most `1/|Aut(I₈ ⊥ A₁)| + 1/23224320`, so the genus is `{I₈ ⊥ A₁, E₇ ⊥ I₂}`
  (`genusClasses_gI8A1`, with `QuadFormsKB.Siegel.Kneser.sum_inv_card_aut_le_mass`), and in fact
  `|Aut(E₇ ⊥ I₂)| = 23224320`, `|Aut E₇| = 2903040` (`card_aut_E7I2`, `card_aut_G7`). A lattice
  represented by `I₈ ⊥ A₁` over every `ℤ_p` is represented by `I₈ ⊥ A₁` or by `E₇ ⊥ I₂`
  (`represents_I8A1_or_E7I2`).
-/

open Matrix

namespace KimKimOh.I8A1

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass QuadFormsKB.Siegel.Kneser KimKimOh.Genera GramLattice

/-! ### `E₇ ⊥ I₂` -/

theorem sumI_G7 : sumI Classification.Sufficiency7.G7 2 = Classification.Sufficiency7.K9 := by
  decide +kernel

theorem sumI_G7_transpose : (sumI Classification.Sufficiency7.G7 2)ᵀ =
    sumI Classification.Sufficiency7.G7 2 := by rw [sumI_G7]; decide +kernel

theorem rootE7_gram : rootE7.gram = Classification.Sufficiency7.G7 := by decide +kernel

theorem posDefGram_G7 : PosDefGram Classification.Sufficiency7.G7 :=
  posDefGram_of_real Classification.Sufficiency7.G7 (by decide +kernel)
      (rootE7_gram ▸ rootE7.posDef)

/-- `E₇` is even, so it has no vector of norm `1`. -/
theorem G7_ne_one (x : Fin 7 → ℤ) : x ⬝ᵥ (Classification.Sufficiency7.G7 *ᵥ x) ≠ 1 := by
  intro h
  have e : x ⬝ᵥ (Classification.Sufficiency7.G7 *ᵥ x) =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6) := by
    simp [Classification.Sufficiency7.G7, dotProduct, mulVec, Fin.sum_univ_succ]; ring
  rw [e] at h
  generalize x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 = t at h
  omega

theorem finite_aut_G7 : Finite (Aut (ofMatrixZ Classification.Sufficiency7.G7)) :=
  IntQF.PosDef.finite_aut (posDef_ofMatrixZ_of_posDefGram _ posDefGram_G7)

/-! ### The automorphism counts -/

/-- `|Aut(A₁ ⊥ I₈)| = 2⁸·8!·2 = 20643840`. -/
theorem card_aut_A1I8 : Nat.card (Aut (ofMatrixZ (sumI Cores.c2.A 8))) = 20643840 := by
  rw [card_aut_sumI Cores.c2.posDefGram_A Cores.c2.A_ne_one 8, Cores.c2.card_aut_A]
  norm_num [Nat.factorial]

/-- The rotation of the coordinates taking `I₈ ⊥ A₁` to `A₁ ⊥ I₈`. -/
def rot9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 1; 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0]

theorem rot9_mul : rot9 * rot9ᵀ = 1 := by decide +kernel

theorem mul_rot9 : rot9ᵀ * rot9 = 1 := by decide +kernel

theorem rot9_gram : rot9ᵀ * sumI Cores.c2.A 8 * rot9 = gI8A1 := by decide +kernel

/-- The rotation as an element of `GL₉(ℤ)`. -/
def rot9GL : GL (Fin 9) ℤ := ⟨rot9, rot9ᵀ, rot9_mul, mul_rot9⟩

theorem intEquiv_A1I8 : IntEquiv (ofMatrixZ (sumI Cores.c2.A 8)) (ofMatrixZ gI8A1) :=
  ⟨rot9GL, fun x => by
    rw [eval_ofMatrixZ, eval_ofMatrixZ, show rot9GL.val = rot9 from rfl, quad_mulVec, rot9_gram]⟩

/-- `|Aut(I₈ ⊥ A₁)| = 20643840`. -/
theorem card_aut_gI8A1 : Nat.card (Aut (ofMatrixZ gI8A1)) = 20643840 :=
  (card_aut_eq_of_intEquiv intEquiv_A1I8).symm.trans card_aut_A1I8

/-- `|Aut(E₇ ⊥ I₂)| = 2²·2!·|Aut E₇|`. -/
theorem card_aut_E7I2_eq : Nat.card (Aut (ofMatrixZ (sumI Classification.Sufficiency7.G7 2))) =
    8 * Nat.card (Aut (ofMatrixZ Classification.Sufficiency7.G7)) := by
  rw [card_aut_sumI posDefGram_G7 G7_ne_one 2]
  norm_num [Nat.factorial]

theorem card_aut_E7I2_le : Nat.card (Aut (ofMatrixZ (sumI Classification.Sufficiency7.G7 2))) ≤
    23224320 := by
  have := E7A1.card_aut_G7_le
  rw [card_aut_E7I2_eq]
  omega

theorem card_aut_E7I2_pos : 0 < Nat.card
    (Aut (ofMatrixZ (sumI Classification.Sufficiency7.G7 2))) := by
  have := finite_aut_G7
  have := Nat.card_pos (α := Aut (ofMatrixZ Classification.Sufficiency7.G7))
  rw [card_aut_E7I2_eq]
  omega

/-! ### `I₈ ⊥ A₁` and `E₇ ⊥ I₂` are in one genus -/

/-- From `E₇ ⊥ I₂` to `I₈ ⊥ A₁` at the odd primes: `A₂ᵀ (I₈ ⊥ A₁) A₂ = 4 (E₇ ⊥ I₂)`. -/
def tE2 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-2, -2, 1, 1, 0, 0, 0, 0, 0; -2, 2, 1, -1, 0, 0, 0, 0, 0; 0, 0, -1, -1, 2, 0, 0, 0, 0;
    0, 0, -1, 1, -2, 2, 0, 0, 0; 0, 0, -1, 1, 0, -2, 2, 0, 0; 0, 0, -1, 1, 0, 0, -2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, 0, 0, 0, -2; 0, 0, -1, 1, 0, 0, 0, 0, 0]

/-- `4 A₂⁻¹`. -/
def dE2 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, -1, -1, -1, -1, -1, 0, 0, 2; -1, 1, -1, -1, -1, -1, 0, 0, 4; 0, 0, -2, -2, -2, -2, 0, 0, 4;
    0, 0, -2, -2, -2, -2, 0, 0, 8; 0, 0, 0, -2, -2, -2, 0, 0, 6; 0, 0, 0, 0, -2, -2, 0, 0, 4;
    0, 0, 0, 0, 0, -2, 0, 0, 2; 0, 0, 0, 0, 0, 0, -2, 0, 0; 0, 0, 0, 0, 0, 0, 0, -2, 0]

/-- From `E₇ ⊥ I₂` to `I₈ ⊥ A₁` at the prime 2: `A₃ᵀ (I₈ ⊥ A₁) A₃ = 9 (E₇ ⊥ I₂)`. -/
def tE3 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-3, -2, 0, 2, 0, 0, 0, -1, 0; 0, -2, 3, -1, 0, 0, 0, -1, 0; 0, 1, 0, -1, 0, 0, 3, -1, 0;
    0, 1, 0, -1, 0, 3, -3, -1, 0; 0, 1, 0, -1, 3, -3, 0, -1, 0; 0, 1, 0, 2, -3, 0, 0, -1, 0;
    3, -2, -3, 2, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, -3; 0, 1, 0, -1, 0, 0, 0, -1, 0]

/-- `9 A₃⁻¹`. -/
def dE3 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-2, 1, 1, 1, 1, 1, 1, 0, -4; -1, -1, 2, 2, 2, 2, -1, 0, -5; -1, 2, 2, 2, 2, 2, -1, 0, -8;
    0, 0, 3, 3, 3, 3, 0, 0, -12; 0, 0, 3, 3, 3, 0, 0, 0, -9; 0, 0, 3, 3, 0, 0, 0, 0, -6;
    0, 0, 3, 0, 0, 0, 0, 0, -3; -1, -1, -1, -1, -1, -1, -1, 0, -2; 0, 0, 0, 0, 0, 0, 0, -3, 0]

theorem tE2_spec : tE2ᵀ * gI8A1 * tE2 = (2 ^ 2 : ℤ) • sumI Classification.Sufficiency7.G7 2 := by
  rw [sumI_G7]; decide +kernel
theorem tE3_spec : tE3ᵀ * gI8A1 * tE3 = (3 ^ 2 : ℤ) • sumI Classification.Sufficiency7.G7 2 := by
  rw [sumI_G7]; decide +kernel
theorem tE2_dE2 : ∀ i j, (tE2 * dE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE2_tE2 : ∀ i j, (dE2 * tE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem tE3_dE3 : ∀ i j, (tE3 * dE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE3_tE3 : ∀ i j, (dE3 * tE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel

theorem eval_scaled_E7I2 {A : Matrix (Fin 9) (Fin 9) ℤ} {c : ℤ}
    (h : Aᵀ * gI8A1 * A = (c ^ 2) • sumI Classification.Sufficiency7.G7 2) (x : Fin 9 → ℤ) :
    (ofMatrixZ gI8A1).eval (A *ᵥ x) = (c ^ 2 •
        ofMatrixZ (sumI Classification.Sufficiency7.G7 2)).eval x := by
  rw [eval_smul_form, eval_ofMatrixZ, eval_ofMatrixZ, quad_mulVec, h, Matrix.smul_mulVec,
    dotProduct_smul,
    smul_eq_mul]

/-- **`I₈ ⊥ A₁` and `E₇ ⊥ I₂` are in one genus.** -/
theorem sameGenus_E7I2 : SameGenus (ofMatrixZ gI8A1)
    (ofMatrixZ (sumI Classification.Sufficiency7.G7 2)) := by
  refine ⟨fun p _ => ?_, ?_⟩
  · by_cases hp2 : p = 2
    · subst hp2
      have hu := isUnit_int_padic 2 3 (by decide)
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[2]) 3 hu.unit (by simp)
        tE3_dE3 dE3_tE3 (eval_scaled_E7I2 tE3_spec)
    · have hu := isUnit_int_padic p 2 (fun h => hp2 (by
        have h2 : p ∣ 2 := by exact_mod_cast h
        exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2))
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[p]) 2 hu.unit (by simp)
        tE2_dE2 dE2_tE2 (eval_scaled_E7I2 tE2_spec)
  · exact isometricGL_of_scaled (Int.castRingHom ℝ) 2 (Units.mk0 2 two_ne_zero) (by simp)
      tE2_dE2 dE2_tE2 (eval_scaled_E7I2 tE2_spec)

/-! ### `I₈ ⊥ A₁` and `E₇ ⊥ I₂` are not equivalent -/

/-- The vectors of norm `1` of `E₇ ⊥ I₂` lie in its `I₂`. -/
theorem E7I2_norm_one {x : Fin (7 + 2) → ℤ}
    (h : x ⬝ᵥ (sumI Classification.Sufficiency7.G7 2 *ᵥ x) = 1) (a : Fin 7) :
    x (Fin.castAdd 2 a) = 0 := by
  obtain ⟨j, s, _, rfl⟩ := (norm_one_vectors posDefGram_G7 G7_ne_one x).mp h
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      ite_eq_right (castAdd_ne_natAdd a j), mul_zero]

theorem gI8A1_single : ∀ i : Fin 9, i.val < 8 →
    (Pi.single i 1 : Fin 9 → ℤ) ⬝ᵥ (gI8A1 *ᵥ Pi.single i 1) = 1 := by
  decide +kernel

/-- `e₀ + e₁ + e₂`. -/
def y3 : Fin 9 → ℤ := ![1, 1, 1, 0, 0, 0, 0, 0, 0]

theorem y3_eq : y3 = Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 := by decide +kernel

theorem gI8A1_y3 : y3 ⬝ᵥ (gI8A1 *ᵥ y3) = 3 := by decide +kernel

/-- **`E₇ ⊥ I₂ ≇ I₈ ⊥ A₁`.** -/
theorem not_intEquiv_E7I2 : ¬ IntEquiv (ofMatrixZ (sumI Classification.Sufficiency7.G7 2))
    (ofMatrixZ gI8A1) := by
  rintro ⟨g, hg⟩
  have hu : ∀ i : Fin 9, i.val < 8 → ∀ a : Fin 7,
      (g.val *ᵥ Pi.single i 1) (Fin.castAdd 2 a) = 0 := by
    intro i hi a
    refine E7I2_norm_one ?_ a
    rw [← eval_ofMatrixZ, hg, eval_ofMatrixZ]
    exact gI8A1_single i hi
  have hq := hg y3
  rw [eval_ofMatrixZ, eval_ofMatrixZ, gI8A1_y3, norm_sumI] at hq
  have h0 : (fun a => (g.val *ᵥ y3) (Fin.castAdd 2 a)) = 0 := by
    funext a
    rw [y3_eq, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hu 0 (by decide) a,
      hu 1 (by decide) a, hu 2 (by decide) a]
    rfl
  rw [h0, Matrix.mulVec_zero, dotProduct_zero, zero_add, Fin.sum_univ_two] at hq
  have key : ∀ s t : ℤ, s ^ 2 + t ^ 2 ≠ 3 := by
    intro s t h
    rcases Int.even_or_odd s with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases Int.even_or_odd t
        with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      ring_nf at h <;> omega
  exact key _ _ hq

/-! ### The genus has two classes -/

/-- The two classes of the genus. -/
def genusI8A1 : Fin 2 → QuadForm ℤ 9 :=
  ![ofMatrixZ gI8A1, ofMatrixZ (sumI Classification.Sufficiency7.G7 2)]

theorem genusI8A1_sameGenus (i : Fin 2) : SameGenus (ofMatrixZ gI8A1) (genusI8A1 i) := by
  fin_cases i
  · exact SameGenus.refl _
  · exact sameGenus_E7I2

theorem genusI8A1_distinct (i j : Fin 2)
    (h : IntEquiv (genusI8A1 i) (genusI8A1 j)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (IsometricGL.symm h) not_intEquiv_E7I2
  · exact absurd h not_intEquiv_E7I2
  · rfl

/-- The lower bounds `1/|Aut|`. -/
theorem genusI8A1_bound (i : Fin 2) :
    (![1 / 20643840, 1 / 23224320] : Fin 2 → ℝ) i ≤ ((Nat.card (Aut (genusI8A1 i)) : ℝ))⁻¹ := by
  fin_cases i
  · simp [genusI8A1, card_aut_gI8A1]
  · show (1 / 23224320 : ℝ) ≤ ((Nat.card
      (Aut (ofMatrixZ (sumI Classification.Sufficiency7.G7 2))) : ℝ))⁻¹
    rw [one_div]
    exact inv_anti₀ (by exact_mod_cast card_aut_E7I2_pos) (by exact_mod_cast card_aut_E7I2_le)

theorem genusI8A1_mass : ∑ i, ((Nat.card (Aut (genusI8A1 i)) : ℝ))⁻¹ =
    Siegel.mass (ofMatrixZ gI8A1) := by
  refine le_antisymm (sum_inv_card_aut_le_mass posDef_gI8A1 genusI8A1 genusI8A1_sameGenus
      genusI8A1_distinct) ?_
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => genusI8A1_bound i)
  rw [mass_gI8A1, Fin.sum_univ_two]
  rfl

/-- **The genus of `I₈ ⊥ A₁` is `{I₈ ⊥ A₁, E₇ ⊥ I₂}`.** -/
theorem genusClasses_gI8A1 : genusClasses (ofMatrixZ gI8A1) =
    Set.range fun i => classOf (genusI8A1 i) :=
  genusClasses_eq_of_sum_eq_mass posDef_gI8A1 genusI8A1 genusI8A1_sameGenus
      genusI8A1_distinct genusI8A1_mass

/-- `|Aut(E₇ ⊥ I₂)| = 23224320`: the mass is `1/20643840 + 1/|Aut(E₇ ⊥ I₂)|`. -/
theorem card_aut_E7I2 : Nat.card (Aut (ofMatrixZ (sumI Classification.Sufficiency7.G7 2))) =
    23224320 := by
  have h := genusI8A1_mass
  rw [Fin.sum_univ_two, mass_gI8A1] at h
  have h0 : ((Nat.card (Aut (genusI8A1 0)) : ℝ))⁻¹ = 1 / 20643840 := by
    simp [genusI8A1, card_aut_gI8A1]
  have h1 : ((Nat.card (Aut (ofMatrixZ (sumI Classification.Sufficiency7.G7 2))) : ℝ))⁻¹ =
      (23224320 : ℝ)⁻¹ := by
    have e : genusI8A1 1 = ofMatrixZ (sumI Classification.Sufficiency7.G7 2) := rfl
    rw [h0, e] at h
    linarith
  exact_mod_cast inv_inj.mp h1

/-- `|Aut E₇| = 2903040`. -/
theorem card_aut_G7 : Nat.card (Aut (ofMatrixZ Classification.Sufficiency7.G7)) = 2903040 := by
  have := card_aut_E7I2
  rw [card_aut_E7I2_eq] at this
  omega

/-! ### The local–global statement -/

/-- `I₈ ⊥ A₁` as a lattice. -/
abbrev latticeI8A1 : GramLattice (Fin 9) := orthogonalSumFin (standardLattice 8) rootA1

theorem latticeI8A1_gram : latticeI8A1.gram = gI8A1 := by decide

/-- **Representation by the genus of `I₈ ⊥ A₁`**: a lattice represented by `I₈ ⊥ A₁` over every
`ℤ_p` is represented by `I₈ ⊥ A₁` or by `E₇ ⊥ I₂`. -/
theorem represents_I8A1_or_E7I2 {v : ℕ} (ℓ : GramLattice (Fin v))
    (h : ∀ p : ℕ, p.Prime → LocallyRepresents gI8A1 ℓ.gram p) :
    (∃ X : Matrix (Fin 9) (Fin v) ℤ, Xᵀ * gI8A1 * X = ℓ.gram) ∨
      ∃ X : Matrix (Fin 9) (Fin v) ℤ, Xᵀ * sumI Classification.Sufficiency7.G7 2 * X = ℓ.gram := by
  have hloc : ∀ (p : ℕ) [Fact p.Prime], Watson1963.RepOver ℤ_[p] (ofMatrixZ gI8A1)
      (ofMatrixZ ℓ.gram) :=
    fun p _ => representsOver_of_locallyRepresents latticeI8A1 (Equiv.refl _) gI8A1
      (by rw [latticeI8A1_gram]; rfl) ℓ p
      (by rw [latticeI8A1_gram]; exact h p Fact.out)
  obtain ⟨f', hg, hr⟩ := Watson1963.exists_sameGenus_rep posDef_gI8A1 (posDef_ofMatrixZ ℓ) hloc
  obtain ⟨i, hi⟩ :=
    exists_intEquiv_of_sum_eq_mass posDef_gI8A1 genusI8A1 genusI8A1_sameGenus
    genusI8A1_distinct
    genusI8A1_mass hg
  fin_cases i
  · exact Or.inl (matrix_of_represents gI8A1_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))
  · exact Or.inr (matrix_of_represents sumI_G7_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))

end KimKimOh.I8A1

