import KimKimOh.Genus.A2I7.Mass
import KimKimOh.Genus.E7g.Aut
import KimKimOh.Bridge.Transfer
import QuadFormsKB.Siegel.NeighborGenus

/-!
# The genus of `A₂ ⊥ I₇`: two classes

`A₂ ⊥ I₇`, with Gram matrix `gA2I7` (`A₂ = [[2, -1], [-1, 2]]` in coordinates 0, 1, then `I₇`), and
`E₇g ⊥ I₁`, with Gram matrix `gE7gI1 = sumI G8 1` (`G8 = E7g.G8 = gluedE7.gram`). This is the first
genus computation in the proof of Theorem 3.3 of Oh, *Universal ℤ-lattices of minimal rank*.

* The Conway–Sloane mass formula gives `mass(A₂ ⊥ I₇) = 1/7741440 + 1/11612160` (`mass_gA2I7`).
* `|Aut(A₂ ⊥ I₇)| = 2⁷·7!·12 = 7741440` (`card_aut_sumI`, with `|Aut A₂| = 12`) and
  `|Aut(E₇g ⊥ I₁)| = 2·|Aut E₇g| ≤ 11612160` (`E7g.card_aut_G8_le`; `E₇g` has no vector of norm 1).
* `A₂ ⊥ I₇` and `E₇g ⊥ I₁` are in one genus (`sameGenus_E7gI1`): integral matrices `A₂`, `A₃` with
  `A₂ᵀ (A₂ ⊥ I₇) A₂ = 4 (E₇g ⊥ I₁)` and `A₃ᵀ (A₂ ⊥ I₇) A₃ = 9 (E₇g ⊥ I₁)`, together with inverses up
  to `4` and `9`, give the equivalences over every `ℤ_p` (`p ≠ 2` from `A₂`, `p = 2` from `A₃`) and
  over `ℝ` (`isometricGL_of_scaled`). `A₂` and `A₃` come from a 2-neighbour and a 3-neighbour of
  `A₂ ⊥ I₇` isometric to `E₇g ⊥ I₁` (`scripts/classification/oh7/a2ik_genus.py`).
* `A₂ ⊥ I₇ ≇ E₇g ⊥ I₁`: the vectors of norm 1 of `E₇g ⊥ I₁` lie in its `I₁` (`E7gI1_norm_one`), so
  two orthogonal unit vectors of `A₂ ⊥ I₇` would map to vectors of `I₁` whose sum has norm 2, not a
  square (`not_intEquiv_E7gI1`).
* The mass is at most `1/|Aut(A₂ ⊥ I₇)| + 1/11612160`, so the genus is `{A₂ ⊥ I₇, E₇g ⊥ I₁}`
  (`genusClasses_gA2I7`, with `QuadFormsKB.Siegel.Kneser.sum_inv_card_aut_le_mass`), and in fact
  `|Aut(E₇g ⊥ I₁)| = 11612160`, `|Aut E₇g| = 5806080` (`card_aut_E7gI1`, `card_aut_G8`). A lattice
  represented by `A₂ ⊥ I₇` over every `ℤ_p` is represented by `A₂ ⊥ I₇` or by `E₇g ⊥ I₁`
  (`represents_A2I7_or_E7gI1`).
-/

open Matrix

namespace KimKimOh.A2I7

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass QuadFormsKB.Siegel.Kneser KimKimOh.Genera GramLattice

/-! ### The automorphism counts -/

theorem gA2I7_eq_A : gA2I7 = sumI Cores.cA2.A 7 := gA2I7_eq_sumI

theorem gE7gI1_eq : gE7gI1 = sumI E7g.G8 1 := gE7gI1_eq_sumI

/-- `|Aut(A₂ ⊥ I₇)| = 2⁷·7!·12 = 7741440`. -/
theorem card_aut_gA2I7 : Nat.card (Aut (ofMatrixZ gA2I7)) = 7741440 := by
  rw [gA2I7_eq_A, card_aut_sumI Cores.cA2.posDefGram_A Cores.cA2.A_ne_one 7, Cores.cA2.card_aut_A]
  norm_num [Nat.factorial]

/-- `|Aut(E₇g ⊥ I₁)| = 2·|Aut E₇g|`. -/
theorem card_aut_E7gI1_eq : Nat.card (Aut (ofMatrixZ gE7gI1)) =
    2 * Nat.card (Aut (ofMatrixZ E7g.G8)) := by
  rw [gE7gI1_eq, card_aut_sumI E7g.posDefGram_G8 E7g.G8_ne_one 1]
  norm_num

theorem card_aut_E7gI1_le : Nat.card (Aut (ofMatrixZ gE7gI1)) ≤ 11612160 := by
  have := E7g.card_aut_G8_le
  rw [card_aut_E7gI1_eq]
  omega

theorem card_aut_E7gI1_pos : 0 < Nat.card (Aut (ofMatrixZ gE7gI1)) := by
  have := E7g.card_aut_G8_pos
  rw [card_aut_E7gI1_eq]
  omega

/-! ### `A₂ ⊥ I₇` and `E₇g ⊥ I₁` are in one genus -/

/-- From `E₇g ⊥ I₁` to `A₂ ⊥ I₇` at the odd primes: `A₂ᵀ (A₂ ⊥ I₇) A₂ = 4 (E₇g ⊥ I₁)`. -/
def tE2 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 0, -1, 2, 2, 0; 0, 0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 2, -2, 0, 1, 0, 0, 0;
    2, 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, -2, 0; 0, -2, 0, 2, -2, 1, 0, 0, 0;
    0, -2, 0, 0, 2, -1, 0, 0, 0; -2, 0, 2, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, -2]

/-- `4 A₂⁻¹`. -/
def dE2 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, -2, 0, 2, -2, 0, 0, 0, 0; 0, -3, -1, 1, -3, -1, -1, 1, 0; 0, -4, 0, 2, -4, 0, 0, 2, 0;
    0, -6, -2, 2, -6, 0, 0, 2, 0; 0, -5, -1, 1, -5, -1, 1, 1, 0; 0, -4, 0, 0, -4, 0, 0, 0, 0;
    2, -4, 0, 0, -2, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, -2]

/-- From `E₇g ⊥ I₁` to `A₂ ⊥ I₇` at the prime 2: `A₃ᵀ (A₂ ⊥ I₇) A₃ = 9 (E₇g ⊥ I₁)`. -/
def tE3 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2, -1, -2, 1, 0, 0, 0, -2, 1; 0, 0, 0, 0, 0, 0, 0, -3, 0; 1, 1, -1, -1, 3, -3, 0, -1, -1;
    1, 1, -1, 2, -3, 0, 0, -1, -1; 1, -2, -1, 2, 0, 0, 0, 2, -1; 1, 1, -1, -1, 0, 3, -3, -1, -1;
    1, 1, -1, -1, 0, 0, 3, 2, -1; 1, -2, 2, -1, 0, 0, 0, -1, -1; -2, -2, -1, 2, 0, 0, 0, -1, -1]

/-- `9 A₃⁻¹`. -/
def dE3 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 3, 0, 0, 3, 0, 0, 0, -3; -3, 6, 0, 0, 3, 0, 0, -3, -3; -4, 8, -1, -1, 5, -1, -1, -1, -4;
    -4, 11, -1, -1, 8, -1, -1, -4, -4; -3, 9, 0, -3, 6, 0, 0, -3, -3; -2, 7, -2, -2,
    4, 1, 1, -2, -2;
    -1, 5, -1, -1, 2, -1, 2, -1, -1; 0, -3, 0, 0, 0, 0, 0, 0, 0; 2, -1, -1, -1, -1, -1, -1, -1, -1]

theorem tE2_spec : tE2ᵀ * gA2I7 * tE2 = (2 ^ 2 : ℤ) • gE7gI1 := by decide +kernel
theorem tE3_spec : tE3ᵀ * gA2I7 * tE3 = (3 ^ 2 : ℤ) • gE7gI1 := by decide +kernel
theorem tE2_dE2 : ∀ i j, (tE2 * dE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE2_tE2 : ∀ i j, (dE2 * tE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem tE3_dE3 : ∀ i j, (tE3 * dE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE3_tE3 : ∀ i j, (dE3 * tE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel

theorem eval_scaled_E7gI1 {A : Matrix (Fin 9) (Fin 9) ℤ} {c : ℤ}
    (h : Aᵀ * gA2I7 * A = (c ^ 2) • gE7gI1) (x : Fin 9 → ℤ) :
    (ofMatrixZ gA2I7).eval (A *ᵥ x) = (c ^ 2 • ofMatrixZ gE7gI1).eval x := by
  rw [eval_smul_form, eval_ofMatrixZ, eval_ofMatrixZ, quad_mulVec, h, Matrix.smul_mulVec,
    dotProduct_smul,
    smul_eq_mul]

/-- **`A₂ ⊥ I₇` and `E₇g ⊥ I₁` are in one genus.** -/
theorem sameGenus_E7gI1 : SameGenus (ofMatrixZ gA2I7) (ofMatrixZ gE7gI1) := by
  refine ⟨fun p _ => ?_, ?_⟩
  · by_cases hp2 : p = 2
    · subst hp2
      have hu := isUnit_int_padic 2 3 (by decide)
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[2]) 3 hu.unit (by simp)
        tE3_dE3 dE3_tE3 (eval_scaled_E7gI1 tE3_spec)
    · have hu := isUnit_int_padic p 2 (fun h => hp2 (by
        have h2 : p ∣ 2 := by exact_mod_cast h
        exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2))
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[p]) 2 hu.unit (by simp)
        tE2_dE2 dE2_tE2 (eval_scaled_E7gI1 tE2_spec)
  · exact isometricGL_of_scaled (Int.castRingHom ℝ) 2 (Units.mk0 2 two_ne_zero) (by simp)
      tE2_dE2 dE2_tE2 (eval_scaled_E7gI1 tE2_spec)

/-! ### `A₂ ⊥ I₇` and `E₇g ⊥ I₁` are not equivalent -/

/-- The vectors of norm 1 of `E₇g ⊥ I₁` lie in its `I₁`. -/
theorem E7gI1_norm_one {x : Fin 9 → ℤ} (h : x ⬝ᵥ (gE7gI1 *ᵥ x) = 1) (a : Fin 8) :
    x (Fin.castAdd 1 a) = 0 := by
  rw [gE7gI1_eq] at h
  obtain ⟨j, s, _, rfl⟩ := (norm_one_vectors (r := 1) E7g.posDefGram_G8 E7g.G8_ne_one x).mp h
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      ite_eq_right (castAdd_ne_natAdd a j), mul_zero]

theorem gA2I7_single : ∀ i : Fin 9, 2 ≤ i.val →
    (Pi.single i 1 : Fin 9 → ℤ) ⬝ᵥ (gA2I7 *ᵥ Pi.single i 1) = 1 := by
  decide +kernel

/-- `e₂ + e₃`. -/
def y2 : Fin 9 → ℤ := ![0, 0, 1, 1, 0, 0, 0, 0, 0]

theorem y2_eq : y2 = Pi.single 2 1 + Pi.single 3 1 := by decide +kernel

theorem gA2I7_y2 : y2 ⬝ᵥ (gA2I7 *ᵥ y2) = 2 := by decide +kernel

/-- **`E₇g ⊥ I₁ ≇ A₂ ⊥ I₇`.** -/
theorem not_intEquiv_E7gI1 : ¬ IntEquiv (ofMatrixZ gE7gI1) (ofMatrixZ gA2I7) := by
  rintro ⟨g, hg⟩
  have hu : ∀ i : Fin 9, 2 ≤ i.val → ∀ a : Fin 8,
      (g.val *ᵥ Pi.single i 1) (Fin.castAdd 1 a) = 0 := by
    intro i hi a
    refine E7gI1_norm_one ?_ a
    rw [← eval_ofMatrixZ, hg, eval_ofMatrixZ]
    exact gA2I7_single i hi
  have hq := hg y2
  rw [eval_ofMatrixZ, eval_ofMatrixZ, gA2I7_y2, gE7gI1_eq, norm_sumI (r := 1) E7g.G8] at hq
  have h0 : (fun a => (g.val *ᵥ y2) (Fin.castAdd 1 a)) = 0 := by
    funext a
    rw [y2_eq, Matrix.mulVec_add, Pi.add_apply, hu 2 (by decide) a, hu 3 (by decide) a]
    rfl
  rw [h0, Matrix.mulVec_zero, dotProduct_zero, zero_add, Fin.sum_univ_one] at hq
  have key : ∀ s : ℤ, s ^ 2 ≠ 2 := by
    intro s h
    have h1 : s ≤ 1 := by nlinarith
    have h2 : -1 ≤ s := by nlinarith
    interval_cases s <;> norm_num at h
  exact key _ hq

/-! ### The genus has two classes -/

/-- The two classes of the genus. -/
def genusA2I7 : Fin 2 → QuadForm ℤ 9 := ![ofMatrixZ gA2I7, ofMatrixZ gE7gI1]

theorem genusA2I7_sameGenus (i : Fin 2) : SameGenus (ofMatrixZ gA2I7) (genusA2I7 i) := by
  fin_cases i
  · exact SameGenus.refl _
  · exact sameGenus_E7gI1

theorem genusA2I7_distinct (i j : Fin 2)
    (h : IntEquiv (genusA2I7 i) (genusA2I7 j)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (IsometricGL.symm h) not_intEquiv_E7gI1
  · exact absurd h not_intEquiv_E7gI1
  · rfl

/-- The lower bounds `1/|Aut|`. -/
theorem genusA2I7_bound (i : Fin 2) :
    (![1 / 7741440, 1 / 11612160] : Fin 2 → ℝ) i ≤ ((Nat.card (Aut (genusA2I7 i)) : ℝ))⁻¹ := by
  fin_cases i
  · simp [genusA2I7, card_aut_gA2I7]
  · show (1 / 11612160 : ℝ) ≤ ((Nat.card (Aut (ofMatrixZ gE7gI1)) : ℝ))⁻¹
    rw [one_div]
    exact inv_anti₀ (by exact_mod_cast card_aut_E7gI1_pos) (by exact_mod_cast card_aut_E7gI1_le)

theorem genusA2I7_mass : ∑ i, ((Nat.card (Aut (genusA2I7 i)) : ℝ))⁻¹ =
    Siegel.mass (ofMatrixZ gA2I7) := by
  refine le_antisymm (sum_inv_card_aut_le_mass posDef_gA2I7 genusA2I7 genusA2I7_sameGenus
      genusA2I7_distinct) ?_
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => genusA2I7_bound i)
  rw [mass_gA2I7, Fin.sum_univ_two]
  rfl

/-- **The genus of `A₂ ⊥ I₇` is `{A₂ ⊥ I₇, E₇g ⊥ I₁}`.** -/
theorem genusClasses_gA2I7 : genusClasses (ofMatrixZ gA2I7) =
    Set.range fun i => classOf (genusA2I7 i) :=
  genusClasses_eq_of_sum_eq_mass posDef_gA2I7 genusA2I7 genusA2I7_sameGenus
      genusA2I7_distinct genusA2I7_mass

/-- `|Aut(E₇g ⊥ I₁)| = 11612160`: the mass is `1/7741440 + 1/|Aut(E₇g ⊥ I₁)|`. -/
theorem card_aut_E7gI1 : Nat.card (Aut (ofMatrixZ gE7gI1)) = 11612160 := by
  have h := genusA2I7_mass
  rw [Fin.sum_univ_two, mass_gA2I7] at h
  have h0 : ((Nat.card (Aut (genusA2I7 0)) : ℝ))⁻¹ = 1 / 7741440 := by
    simp [genusA2I7, card_aut_gA2I7]
  have h1 : ((Nat.card (Aut (ofMatrixZ gE7gI1)) : ℝ))⁻¹ = (11612160 : ℝ)⁻¹ := by
    have e : genusA2I7 1 = ofMatrixZ gE7gI1 := rfl
    rw [h0, e] at h
    linarith
  exact_mod_cast inv_inj.mp h1

/-- `|Aut E₇g| = 5806080`. -/
theorem card_aut_G8 : Nat.card (Aut (ofMatrixZ E7g.G8)) = 5806080 := by
  have := card_aut_E7gI1
  rw [card_aut_E7gI1_eq] at this
  omega

/-! ### The local–global statement -/

/-- `A₂ ⊥ I₇` as a lattice. -/
abbrev latticeA2I7 : GramLattice (Fin 9) := orthogonalSumFin rootA2 (standardLattice 7)

theorem latticeA2I7_gram : latticeA2I7.gram = gA2I7 := by decide

/-- **Representation by the genus of `A₂ ⊥ I₇`**: a lattice represented by `A₂ ⊥ I₇` over every
`ℤ_p` is represented by `A₂ ⊥ I₇` or by `E₇g ⊥ I₁`. -/
theorem represents_A2I7_or_E7gI1 {v : ℕ} (ℓ : GramLattice (Fin v))
    (h : ∀ p : ℕ, p.Prime → LocallyRepresents gA2I7 ℓ.gram p) :
    (∃ X : Matrix (Fin 9) (Fin v) ℤ, Xᵀ * gA2I7 * X = ℓ.gram) ∨
      ∃ X : Matrix (Fin 9) (Fin v) ℤ, Xᵀ * gE7gI1 * X = ℓ.gram := by
  have hloc : ∀ (p : ℕ) [Fact p.Prime], Watson1963.RepOver ℤ_[p] (ofMatrixZ gA2I7)
      (ofMatrixZ ℓ.gram) :=
    fun p _ => representsOver_of_locallyRepresents latticeA2I7 (Equiv.refl _) gA2I7
      (by rw [latticeA2I7_gram]; rfl) ℓ p
      (by rw [latticeA2I7_gram]; exact h p Fact.out)
  obtain ⟨f', hg, hr⟩ := Watson1963.exists_sameGenus_rep posDef_gA2I7 (posDef_ofMatrixZ ℓ) hloc
  obtain ⟨i, hi⟩ :=
    exists_intEquiv_of_sum_eq_mass posDef_gA2I7 genusA2I7 genusA2I7_sameGenus
    genusA2I7_distinct
    genusA2I7_mass hg
  fin_cases i
  · exact Or.inl (matrix_of_represents gA2I7_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))
  · exact Or.inr (matrix_of_represents gE7gI1_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))

end KimKimOh.A2I7
