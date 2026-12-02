import KimKimOh.Genus.A2I8.Mass
import KimKimOh.Genus.A2I7.Genus

/-!
# The genus of `A₂ ⊥ I₈`: two classes

`A₂ ⊥ I₈`, with Gram matrix `gA2I8` (`A₂ = [[2, -1], [-1, 2]]` in coordinates 0, 1, then `I₈`), and
`E₇g ⊥ I₂`, with Gram matrix `gE7gI2 = sumI G8 2` (`G8 = E7g.G8 = gluedE7.gram`). This is the second
genus computation in the proof of Theorem 3.3 of Oh, *Universal ℤ-lattices of minimal rank*.

* The Conway–Sloane mass formula gives `mass(A₂ ⊥ I₈) = 1/123863040 + 1/46448640` (`mass_gA2I8`).
* `|Aut(A₂ ⊥ I₈)| = 2⁸·8!·12 = 123863040` (`card_aut_sumI`, with `|Aut A₂| = 12`) and
  `|Aut(E₇g ⊥ I₂)| = 2²·2!·|Aut E₇g| = 46448640` (`A2I7.card_aut_G8`; `E₇g` has no vector of norm
  1).
* `A₂ ⊥ I₈` and `E₇g ⊥ I₂` are in one genus (`sameGenus_E7gI2`): integral matrices `A₂`, `A₃` with
  `A₂ᵀ (A₂ ⊥ I₈) A₂ = 4 (E₇g ⊥ I₂)` and `A₃ᵀ (A₂ ⊥ I₈) A₃ = 9 (E₇g ⊥ I₂)`, together with inverses up
  to `4` and `9`, give the equivalences over every `ℤ_p` (`p ≠ 2` from `A₂`, `p = 2` from `A₃`) and
  over `ℝ` (`isometricGL_of_scaled`). `A₂` and `A₃` come from a 2-neighbour and a 3-neighbour of
  `A₂ ⊥ I₈` isometric to `E₇g ⊥ I₂` (`scripts/classification/oh7/a2ik_genus.py`).
* `A₂ ⊥ I₈ ≇ E₇g ⊥ I₂`: the vectors of norm 1 of `E₇g ⊥ I₂` lie in its `I₂` (`E7gI2_norm_one`), so
  three orthogonal unit vectors of `A₂ ⊥ I₈` would map to vectors of `I₂` whose sum has norm 3, not
  a sum of two squares (`not_intEquiv_E7gI2`).
* The mass is `1/|Aut(A₂ ⊥ I₈)| + 1/|Aut(E₇g ⊥ I₂)|`, so the genus is `{A₂ ⊥ I₈, E₇g ⊥ I₂}`
  (`genusClasses_gA2I8`). A lattice represented by `A₂ ⊥ I₈` over every `ℤ_p` is represented by
  `A₂ ⊥ I₈` or by `E₇g ⊥ I₂` (`represents_A2I8_or_E7gI2`).
-/

open Matrix

namespace KimKimOh.A2I8

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass QuadFormsKB.Siegel.Kneser KimKimOh.Genera GramLattice

/-! ### The automorphism counts -/

theorem gA2I8_eq_A : gA2I8 = sumI Cores.cA2.A 8 := gA2I8_eq_sumI

theorem gE7gI2_eq : gE7gI2 = sumI E7g.G8 2 := gE7gI2_eq_sumI

/-- `|Aut(A₂ ⊥ I₈)| = 2⁸·8!·12 = 123863040`. -/
theorem card_aut_gA2I8 : Nat.card (Aut (ofMatrixZ gA2I8)) = 123863040 := by
  rw [gA2I8_eq_A, card_aut_sumI Cores.cA2.posDefGram_A Cores.cA2.A_ne_one 8, Cores.cA2.card_aut_A]
  norm_num [Nat.factorial]

/-- `|Aut(E₇g ⊥ I₂)| = 2²·2!·|Aut E₇g| = 46448640`. -/
theorem card_aut_E7gI2 : Nat.card (Aut (ofMatrixZ gE7gI2)) = 46448640 := by
  rw [gE7gI2_eq, card_aut_sumI E7g.posDefGram_G8 E7g.G8_ne_one 2, A2I7.card_aut_G8]
  norm_num [Nat.factorial]

/-! ### `A₂ ⊥ I₈` and `E₇g ⊥ I₂` are in one genus -/

/-- From `E₇g ⊥ I₂` to `A₂ ⊥ I₈` at the odd primes: `A₂ᵀ (A₂ ⊥ I₈) A₂ = 4 (E₇g ⊥ I₂)`. -/
def tE2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, -1, 2, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 2, -2, 0, 1, 0, 0, 0, 0;
    2, 0, 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, -2, 0, 0; 0, -2, 0, 2, -2, 1, 0, 0, 0, 0;
    0, -2, 0, 0, 2, -1, 0, 0, 0, 0; -2, 0, 2, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0]

/-- `4 A₂⁻¹`. -/
def dE2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, -2, 0, 2, -2, 0, 0, 0, 0, 0; 0, -3, -1, 1, -3, -1, -1, 1, 0, 0;
    0, -4, 0, 2, -4, 0, 0, 2, 0, 0; 0, -6, -2, 2, -6, 0, 0, 2, 0, 0;
    0, -5, -1, 1, -5, -1, 1, 1, 0, 0; 0, -4, 0, 0, -4, 0, 0, 0, 0, 0;
    2, -4, 0, 0, -2, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0]

/-- From `E₇g ⊥ I₂` to `A₂ ⊥ I₈` at the prime 2: `A₃ᵀ (A₂ ⊥ I₈) A₃ = 9 (E₇g ⊥ I₂)`. -/
def tE3 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, -1, -2, 1, 0, 0, 0, -2, 0, 1; 0, 0, 0, 0, 0, 0, 0, -3, 0, 0;
    1, 1, -1, -1, 3, -3, 0, -1, 0, -1; 1, 1, -1, 2, -3, 0, 0, -1, 0, -1;
    1, -2, -1, 2, 0, 0, 0, 2, 0, -1; 1, 1, -1, -1, 0, 3, -3, -1, 0, -1;
    1, 1, -1, -1, 0, 0, 3, 2, 0, -1; 1, -2, 2, -1, 0, 0, 0, -1, 0, -1;
    -2, -2, -1, 2, 0, 0, 0, -1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 0, -3, 0]

/-- `9 A₃⁻¹`. -/
def dE3 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 3, 0, 0, 3, 0, 0, 0, -3, 0; -3, 6, 0, 0, 3, 0, 0, -3, -3, 0;
    -4, 8, -1, -1, 5, -1, -1, -1, -4, 0; -4, 11, -1, -1, 8, -1, -1, -4, -4, 0;
    -3, 9, 0, -3, 6, 0, 0, -3, -3, 0; -2, 7, -2, -2, 4, 1, 1, -2, -2, 0;
    -1, 5, -1, -1, 2, -1, 2, -1, -1, 0; 0, -3, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -3; 2, -1, -1, -1, -1, -1, -1, -1, -1, 0]

theorem tE2_spec : tE2ᵀ * gA2I8 * tE2 = (2 ^ 2 : ℤ) • gE7gI2 := by decide +kernel
theorem tE3_spec : tE3ᵀ * gA2I8 * tE3 = (3 ^ 2 : ℤ) • gE7gI2 := by decide +kernel
theorem tE2_dE2 : ∀ i j, (tE2 * dE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE2_tE2 : ∀ i j, (dE2 * tE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem tE3_dE3 : ∀ i j, (tE3 * dE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE3_tE3 : ∀ i j, (dE3 * tE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel

theorem eval_scaled_E7gI2 {A : Matrix (Fin 10) (Fin 10) ℤ} {c : ℤ}
    (h : Aᵀ * gA2I8 * A = (c ^ 2) • gE7gI2) (x : Fin 10 → ℤ) :
    (ofMatrixZ gA2I8).eval (A *ᵥ x) = (c ^ 2 • ofMatrixZ gE7gI2).eval x := by
  rw [eval_smul_form, eval_ofMatrixZ, eval_ofMatrixZ, quad_mulVec, h, Matrix.smul_mulVec,
    dotProduct_smul,
    smul_eq_mul]

/-- **`A₂ ⊥ I₈` and `E₇g ⊥ I₂` are in one genus.** -/
theorem sameGenus_E7gI2 : SameGenus (ofMatrixZ gA2I8) (ofMatrixZ gE7gI2) := by
  refine ⟨fun p _ => ?_, ?_⟩
  · by_cases hp2 : p = 2
    · subst hp2
      have hu := isUnit_int_padic 2 3 (by decide)
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[2]) 3 hu.unit (by simp)
        tE3_dE3 dE3_tE3 (eval_scaled_E7gI2 tE3_spec)
    · have hu := isUnit_int_padic p 2 (fun h => hp2 (by
        have h2 : p ∣ 2 := by exact_mod_cast h
        exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2))
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[p]) 2 hu.unit (by simp)
        tE2_dE2 dE2_tE2 (eval_scaled_E7gI2 tE2_spec)
  · exact isometricGL_of_scaled (Int.castRingHom ℝ) 2 (Units.mk0 2 two_ne_zero) (by simp)
      tE2_dE2 dE2_tE2 (eval_scaled_E7gI2 tE2_spec)

/-! ### `A₂ ⊥ I₈` and `E₇g ⊥ I₂` are not equivalent -/

/-- The vectors of norm 1 of `E₇g ⊥ I₂` lie in its `I₂`. -/
theorem E7gI2_norm_one {x : Fin 10 → ℤ} (h : x ⬝ᵥ (gE7gI2 *ᵥ x) = 1) (a : Fin 8) :
    x (Fin.castAdd 2 a) = 0 := by
  rw [gE7gI2_eq] at h
  obtain ⟨j, s, _, rfl⟩ := (norm_one_vectors (r := 2) E7g.posDefGram_G8 E7g.G8_ne_one x).mp h
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      ite_eq_right (castAdd_ne_natAdd a j), mul_zero]

theorem gA2I8_single : ∀ i : Fin 10, 2 ≤ i.val →
    (Pi.single i 1 : Fin 10 → ℤ) ⬝ᵥ (gA2I8 *ᵥ Pi.single i 1) = 1 := by
  decide +kernel

/-- `e₂ + e₃ + e₄`. -/
def y3 : Fin 10 → ℤ := ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0]

theorem y3_eq : y3 = Pi.single 2 1 + Pi.single 3 1 + Pi.single 4 1 := by decide +kernel

theorem gA2I8_y3 : y3 ⬝ᵥ (gA2I8 *ᵥ y3) = 3 := by decide +kernel

/-- **`E₇g ⊥ I₂ ≇ A₂ ⊥ I₈`.** -/
theorem not_intEquiv_E7gI2 : ¬ IntEquiv (ofMatrixZ gE7gI2) (ofMatrixZ gA2I8) := by
  rintro ⟨g, hg⟩
  have hu : ∀ i : Fin 10, 2 ≤ i.val → ∀ a : Fin 8,
      (g.val *ᵥ Pi.single i 1) (Fin.castAdd 2 a) = 0 := by
    intro i hi a
    refine E7gI2_norm_one ?_ a
    rw [← eval_ofMatrixZ, hg, eval_ofMatrixZ]
    exact gA2I8_single i hi
  have hq := hg y3
  rw [eval_ofMatrixZ, eval_ofMatrixZ, gA2I8_y3, gE7gI2_eq, norm_sumI (r := 2) E7g.G8] at hq
  have h0 : (fun a => (g.val *ᵥ y3) (Fin.castAdd 2 a)) = 0 := by
    funext a
    rw [y3_eq, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hu 2 (by decide) a,
      hu 3 (by decide) a, hu 4 (by decide) a]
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
def genusA2I8 : Fin 2 → QuadForm ℤ 10 := ![ofMatrixZ gA2I8, ofMatrixZ gE7gI2]

theorem genusA2I8_sameGenus (i : Fin 2) : SameGenus (ofMatrixZ gA2I8) (genusA2I8 i) := by
  fin_cases i
  · exact SameGenus.refl _
  · exact sameGenus_E7gI2

theorem genusA2I8_distinct (i j : Fin 2)
    (h : IntEquiv (genusA2I8 i) (genusA2I8 j)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (IsometricGL.symm h) not_intEquiv_E7gI2
  · exact absurd h not_intEquiv_E7gI2
  · rfl

theorem genusA2I8_mass : ∑ i, ((Nat.card (Aut (genusA2I8 i)) : ℝ))⁻¹ =
    Siegel.mass (ofMatrixZ gA2I8) := by
  rw [mass_gA2I8, Fin.sum_univ_two]
  show ((Nat.card (Aut (ofMatrixZ gA2I8)) : ℝ))⁻¹ + ((Nat.card (Aut (ofMatrixZ gE7gI2)) : ℝ))⁻¹ = _
  rw [card_aut_gA2I8, card_aut_E7gI2]
  norm_num

/-- **The genus of `A₂ ⊥ I₈` is `{A₂ ⊥ I₈, E₇g ⊥ I₂}`.** -/
theorem genusClasses_gA2I8 : genusClasses (ofMatrixZ gA2I8) =
    Set.range fun i => classOf (genusA2I8 i) :=
  genusClasses_eq_of_sum_eq_mass posDef_gA2I8 genusA2I8 genusA2I8_sameGenus
      genusA2I8_distinct genusA2I8_mass

/-! ### The local–global statement -/

/-- `A₂ ⊥ I₈` as a lattice. -/
abbrev latticeA2I8 : GramLattice (Fin 10) := orthogonalSumFin rootA2 (standardLattice 8)

theorem latticeA2I8_gram : latticeA2I8.gram = gA2I8 := by decide

/-- **Representation by the genus of `A₂ ⊥ I₈`**: a lattice represented by `A₂ ⊥ I₈` over every
`ℤ_p` is represented by `A₂ ⊥ I₈` or by `E₇g ⊥ I₂`. -/
theorem represents_A2I8_or_E7gI2 {v : ℕ} (ℓ : GramLattice (Fin v))
    (h : ∀ p : ℕ, p.Prime → LocallyRepresents gA2I8 ℓ.gram p) :
    (∃ X : Matrix (Fin 10) (Fin v) ℤ, Xᵀ * gA2I8 * X = ℓ.gram) ∨
      ∃ X : Matrix (Fin 10) (Fin v) ℤ, Xᵀ * gE7gI2 * X = ℓ.gram := by
  have hloc : ∀ (p : ℕ) [Fact p.Prime], Watson1963.RepOver ℤ_[p] (ofMatrixZ gA2I8)
      (ofMatrixZ ℓ.gram) :=
    fun p _ => representsOver_of_locallyRepresents latticeA2I8 (Equiv.refl _) gA2I8
      (by rw [latticeA2I8_gram]; rfl) ℓ p
      (by rw [latticeA2I8_gram]; exact h p Fact.out)
  obtain ⟨f', hg, hr⟩ := Watson1963.exists_sameGenus_rep posDef_gA2I8 (posDef_ofMatrixZ ℓ) hloc
  obtain ⟨i, hi⟩ :=
    exists_intEquiv_of_sum_eq_mass posDef_gA2I8 genusA2I8 genusA2I8_sameGenus
    genusA2I8_distinct
    genusA2I8_mass hg
  fin_cases i
  · exact Or.inl (matrix_of_represents gA2I8_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))
  · exact Or.inr (matrix_of_represents gE7gI2_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))

end KimKimOh.A2I8
