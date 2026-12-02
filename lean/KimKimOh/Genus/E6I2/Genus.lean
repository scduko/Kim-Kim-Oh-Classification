import KimKimOh.Genus.E6I2.Mass
import KimKimOh.Genus.E6I2.Aut
import KimKimOh.Bridge.Transfer
import QuadFormsKB.Siegel.NeighborGenus

/-!
# The genus of `⟨3⟩ ⊥ I₇`: two classes

`⟨3⟩ ⊥ I₇`, with Gram matrix `g3I7 = sumI [3] 7`, and `E₆ ⊥ I₂`, with Gram matrix
`gE6I2 = sumI G6 2`.

* The Conway–Sloane mass formula gives `mass(⟨3⟩ ⊥ I₇) = 1/829440 + 1/1290240` (`mass_g3I7`).
* `|Aut(⟨3⟩ ⊥ I₇)| = 2⁷·7!·2 = 1290240` (`card_aut_sumI`, `|Aut ⟨3⟩| = 2`) and
  `|Aut(E₆ ⊥ I₂)| = 2²·2!·|Aut E₆| ≤ 829440` (`card_aut_G6_le`).
* `⟨3⟩ ⊥ I₇` and `E₆ ⊥ I₂` are in one genus (`sameGenus_E6I2`): integral matrices `A₂`, `A₃` with
  `A₂ᵀ (⟨3⟩ ⊥ I₇) A₂ = 4 (E₆ ⊥ I₂)` and `A₃ᵀ (⟨3⟩ ⊥ I₇) A₃ = 9 (E₆ ⊥ I₂)`, together with inverses up
  to `4` and `9`, from a 2-neighbour and a 3-neighbour of `⟨3⟩ ⊥ I₇` isometric to `E₆ ⊥ I₂`
  (`scripts/classification/oh6/e6i2_genus.py`). They also give the local representations
  `⟨3⟩ ⊥ I₇ → E₆ ⊥ I₂` over every `ℤ_p` (`locallyRepresents_g3I7_gE6I2`).
* `⟨3⟩ ⊥ I₇ ≇ E₆ ⊥ I₂`: the vectors of norm `1` of `E₆ ⊥ I₂` lie in its `I₂`, so three orthogonal
  unit vectors of `⟨3⟩ ⊥ I₇` would map to vectors of `I₂` whose sum has norm `3`
  (`not_intEquiv_E6I2`).
* Hence the genus is `{⟨3⟩ ⊥ I₇, E₆ ⊥ I₂}` (`genusClasses_g3I7`), and a lattice represented by
  `⟨3⟩ ⊥ I₇` over every `ℤ_p` is represented by `⟨3⟩ ⊥ I₇` or by `E₆ ⊥ I₂`
  (`represents_3I7_or_E6I2`).
-/

open Matrix

namespace KimKimOh.E6I2

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass QuadFormsKB.Siegel.Kneser KimKimOh.Genera GramLattice

/-! ### Automorphisms -/

theorem posDefGram_G6 : PosDefGram G6 :=
  posDefGram_of_real G6 G6_transpose (rootE6_gram ▸ rootE6.posDef)

/-- `E₆` is even, so it has no vector of norm `1`. -/
theorem G6_ne_one (x : Fin 6 → ℤ) : x ⬝ᵥ (G6 *ᵥ x) ≠ 1 := by
  intro h
  have e : x ⬝ᵥ (G6 *ᵥ x) = 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5) := by
    simp [G6, dotProduct, mulVec, Fin.sum_univ_succ]; ring
  rw [e] at h
  generalize x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 -
      x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 = t at h
  omega

theorem finite_aut_G6 : Finite (Aut (ofMatrixZ G6)) :=
  IntQF.PosDef.finite_aut (posDef_ofMatrixZ_of_posDefGram _ posDefGram_G6)

/-- `|Aut(E₆ ⊥ I₂)| = 2²·2!·|Aut E₆|`. -/
theorem card_aut_gE6I2_eq : Nat.card (Aut (ofMatrixZ gE6I2)) =
    8 * Nat.card (Aut (ofMatrixZ G6)) := by
  rw [card_aut_sumI posDefGram_G6 G6_ne_one 2]
  norm_num [Nat.factorial]

theorem card_aut_gE6I2_le : Nat.card (Aut (ofMatrixZ gE6I2)) ≤ 829440 := by
  have := card_aut_G6_le
  rw [card_aut_gE6I2_eq]
  omega

theorem card_aut_gE6I2_pos : 0 < Nat.card (Aut (ofMatrixZ gE6I2)) := by
  have := finite_aut_G6
  have := Nat.card_pos (α := Aut (ofMatrixZ G6))
  rw [card_aut_gE6I2_eq]
  omega

theorem posDefGram_three : PosDefGram (!![3] : Matrix (Fin 1) (Fin 1) ℤ) := by
  refine ⟨by decide, fun x hx => ?_⟩
  have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
  have : x ⬝ᵥ (gramQ !![3] *ᵥ x) = 3 * x 0 ^ 2 := by
    simp [gramQ, dotProduct, mulVec]; ring
  rw [this]
  positivity

theorem three_ne_one : ∀ x : Fin 1 → ℤ, x ⬝ᵥ ((!![3] : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ x) ≠ 1 :=
  ne_one_of_box _ posDefGram_three (C := !![1]) (D := 6) (B := 0) (by decide)
    (by norm_num) (by decide)
    (by decide)

set_option maxRecDepth 100000 in
theorem card_aut_three : Nat.card (Aut (ofMatrixZ (!![3] : Matrix (Fin 1) (Fin 1) ℤ))) = 2 :=
  card_aut_eq_of_cert (Q := ofMatrixZ !![3]) (posDef_ofMatrixZ_of_posDefGram _ posDefGram_three)
    (C := !![1]) (D := 6) (B := 1) (by decide) (by norm_num) (by decide)
    [!![-1], !![1]] (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `|Aut(⟨3⟩ ⊥ I₇)| = 2⁷·7!·2 = 1290240`. -/
theorem card_aut_g3I7 : Nat.card (Aut (ofMatrixZ g3I7)) = 1290240 := by
  rw [card_aut_sumI posDefGram_three three_ne_one 7, card_aut_three]
  norm_num [Nat.factorial]

/-! ### `⟨3⟩ ⊥ I₇` and `E₆ ⊥ I₂` are in one genus -/

/-- `A₂ᵀ (⟨3⟩ ⊥ I₇) A₂ = 4 (E₆ ⊥ I₂)`, from a 2-neighbour. -/
def tE2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, 0, 1, 0, 0, 0, 0; -1, -1, 2, -1, 0, 0, 0, 0; -1, 1, 0, -1, 0, 2, 0, 0;
    -1, 1, 0, -1, 2, -2, 0, 0;
    -1, 1, 0, 1, -2, 0, 0, 0; -1, 1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2, 0; 0, 0, 0,
    0, 0, 0, 0, -2]

/-- `4 A₂⁻¹`. -/
def dE2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, -1, 1, 0, 0; 0, -2, 0, 0, 0, 2, 0, 0; 1, -1, -1, -1, -1, 3, 0, 0;
    3, -3, -1, -1, -1, 3, 0, 0;
    2, -2, 0, 0, -2, 2, 0, 0; 1, -1, 1, -1, -1, 1, 0, 0; 0, 0, 0, 0, 0, 0, -2, 0; 0, 0, 0,
    0, 0, 0, 0, -2]

/-- `A₃ᵀ (⟨3⟩ ⊥ I₇) A₃ = 9 (E₆ ⊥ I₂)`, from a 3-neighbour. -/
def tE3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, 0, 1, 0, 0, 0, -1, 0; 1, -3, -2, 3, 0, 0, -1, 0; 1, 0, -2, 0, 0, 0, -1, 0;
    1, 0, 1, -3, 3, 0, -1, 0;
    1, 0, 1, 0, -3, 3, -1, 0; 1, 0, 1, 0, 0, -3, -1, 0; 1, 3, -2, 0, 0, 0, -1, 0; 0, 0, 0,
    0, 0, 0, 0, -3]

/-- `9 A₃⁻¹`. -/
def dE3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-3, 1, -2, 1, 1, 1, 1, 0; 0, 0, -3, 0, 0, 0, 3, 0; 0, 1, -5, 1, 1, 1, 1, 0;
    0, 3, -6, 0, 0, 0, 3, 0;
    0, 2, -4, 2, -1, -1, 2, 0; 0, 1, -2, 1, 1, -2, 1, 0; -3, -1, -1, -1, -1, -1, -1, 0; 0, 0, 0,
    0, 0, 0, 0, -3]

theorem tE2_spec : tE2ᵀ * g3I7 * tE2 = (2 ^ 2 : ℤ) • gE6I2 := by decide +kernel
theorem tE3_spec : tE3ᵀ * g3I7 * tE3 = (3 ^ 2 : ℤ) • gE6I2 := by decide +kernel
theorem tE2_dE2 : ∀ i j, (tE2 * dE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE2_tE2 : ∀ i j, (dE2 * tE2) i j = if i = j then (2 : ℤ) ^ 2 else 0 := by decide +kernel
theorem tE3_dE3 : ∀ i j, (tE3 * dE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel
theorem dE3_tE3 : ∀ i j, (dE3 * tE3) i j = if i = j then (3 : ℤ) ^ 2 else 0 := by decide +kernel

theorem eval_scaled_E6I2 {A : Matrix (Fin 8) (Fin 8) ℤ} {c : ℤ}
    (h : Aᵀ * g3I7 * A = (c ^ 2) • gE6I2)
    (x : Fin 8 → ℤ) :
    (ofMatrixZ g3I7).eval (A *ᵥ x) = (c ^ 2 • ofMatrixZ gE6I2).eval x := by
  rw [eval_smul_form, eval_ofMatrixZ, eval_ofMatrixZ, quad_mulVec, h, Matrix.smul_mulVec,
    dotProduct_smul,
    smul_eq_mul]

/-- **`⟨3⟩ ⊥ I₇` and `E₆ ⊥ I₂` are in one genus.** -/
theorem sameGenus_E6I2 : SameGenus (ofMatrixZ g3I7) (ofMatrixZ gE6I2) := by
  refine ⟨fun p _ => ?_, ?_⟩
  · by_cases hp2 : p = 2
    · subst hp2
      have hu := isUnit_int_padic 2 3 (by decide)
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[2]) 3 hu.unit (by simp)
        tE3_dE3 dE3_tE3 (eval_scaled_E6I2 tE3_spec)
    · have hu := isUnit_int_padic p 2 (fun h => hp2 (by
        have h2 : p ∣ 2 := by exact_mod_cast h
        exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2))
      exact isometricGL_of_scaled (Int.castRingHom ℤ_[p]) 2 hu.unit (by simp)
        tE2_dE2 dE2_tE2 (eval_scaled_E6I2 tE2_spec)
  · exact isometricGL_of_scaled (Int.castRingHom ℝ) 2 (Units.mk0 2 two_ne_zero) (by simp)
      tE2_dE2 dE2_tE2 (eval_scaled_E6I2 tE2_spec)

/-- A scaled representation `Tᵀ K T = c² M` with `p ∤ c` is a representation over `ℤ_p`. -/
theorem locallyRepresents_of_scaled {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℤ}
    {M : Matrix (Fin m) (Fin m) ℤ}
    (T : Matrix (Fin n) (Fin m) ℤ) {c : ℤ} (h : Tᵀ * K * T = (c ^ 2) • M) {p : ℕ} (hp : p.Prime)
    (hc : ¬ (p : ℤ) ∣ c) : LocallyRepresents K M p := by
  intro k
  have hcop : IsCoprime c ((p : ℤ) ^ k) :=
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hc).symm.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u • T, fun i j => ?_⟩
  have e0 : (u • T)ᵀ * K * (u • T) = (u * u) • (Tᵀ * K * T) := by
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : ((u • T)ᵀ * K * (u • T)) i j - M i j = (u * c - 1) * (u * c + 1) * M i j := by
    rw [e0, h, smul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨-v, by linear_combination huv⟩ _) _

/-- **`⟨3⟩ ⊥ I₇` represents `E₆ ⊥ I₂` over every `ℤ_p`.** -/
theorem locallyRepresents_g3I7_gE6I2 (p : ℕ) (hp : p.Prime) : LocallyRepresents g3I7 gE6I2 p := by
  by_cases hp2 : p = 2
  · subst hp2
    exact locallyRepresents_of_scaled tE3 tE3_spec hp (by decide)
  · refine locallyRepresents_of_scaled tE2 tE2_spec hp fun h => hp2 ?_
    have h2 : p ∣ 2 := by exact_mod_cast h
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2

/-! ### `⟨3⟩ ⊥ I₇` and `E₆ ⊥ I₂` are not equivalent -/

/-- The vectors of norm `1` of `E₆ ⊥ I₂` lie in its `I₂`. -/
theorem E6I2_norm_one {x : Fin (6 + 2) → ℤ} (h : x ⬝ᵥ (gE6I2 *ᵥ x) = 1) (a : Fin 6) :
    x (Fin.castAdd 2 a) = 0 := by
  obtain ⟨j, s, _, rfl⟩ := (norm_one_vectors posDefGram_G6 G6_ne_one x).mp h
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      ite_eq_right (castAdd_ne_natAdd a j), mul_zero]

theorem g3I7_single : ∀ i : Fin 8, 0 < i.val →
    (Pi.single i 1 : Fin 8 → ℤ) ⬝ᵥ (g3I7 *ᵥ Pi.single i 1) = 1 := by
  decide +kernel

/-- `e₁ + e₂ + e₃`. -/
def y3 : Fin 8 → ℤ := ![0, 1, 1, 1, 0, 0, 0, 0]

theorem y3_eq : y3 = Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1 := by decide +kernel

theorem g3I7_y3 : y3 ⬝ᵥ (g3I7 *ᵥ y3) = 3 := by decide +kernel

/-- **`E₆ ⊥ I₂ ≇ ⟨3⟩ ⊥ I₇`.** -/
theorem not_intEquiv_E6I2 : ¬ IntEquiv (ofMatrixZ gE6I2) (ofMatrixZ g3I7) := by
  rintro ⟨g, hg⟩
  have hu : ∀ i : Fin 8, 0 < i.val → ∀ a : Fin 6,
      (g.val *ᵥ Pi.single i 1) (Fin.castAdd 2 a) = 0 := by
    intro i hi a
    refine E6I2_norm_one ?_ a
    rw [← eval_ofMatrixZ, hg, eval_ofMatrixZ]
    exact g3I7_single i hi
  have hq := hg y3
  rw [eval_ofMatrixZ, eval_ofMatrixZ, g3I7_y3, norm_sumI] at hq
  have h0 : (fun a => (g.val *ᵥ y3) (Fin.castAdd 2 a)) = 0 := by
    funext a
    rw [y3_eq, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hu 1 (by decide) a,
      hu 2 (by decide) a, hu 3 (by decide) a]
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
def genusE6I2 : Fin 2 → QuadForm ℤ 8 := ![ofMatrixZ g3I7, ofMatrixZ gE6I2]

theorem genusE6I2_sameGenus (i : Fin 2) : SameGenus (ofMatrixZ g3I7) (genusE6I2 i) := by
  fin_cases i
  · exact SameGenus.refl _
  · exact sameGenus_E6I2

theorem genusE6I2_distinct (i j : Fin 2)
    (h : IntEquiv (genusE6I2 i) (genusE6I2 j)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (IsometricGL.symm h) not_intEquiv_E6I2
  · exact absurd h not_intEquiv_E6I2
  · rfl

/-- The lower bounds `1/|Aut|`. -/
theorem genusE6I2_bound (i : Fin 2) :
    (![1 / 1290240, 1 / 829440] : Fin 2 → ℝ) i ≤ ((Nat.card (Aut (genusE6I2 i)) : ℝ))⁻¹ := by
  fin_cases i
  · simp [genusE6I2, card_aut_g3I7]
  · show (1 / 829440 : ℝ) ≤ ((Nat.card (Aut (ofMatrixZ gE6I2)) : ℝ))⁻¹
    rw [one_div]
    exact inv_anti₀ (by exact_mod_cast card_aut_gE6I2_pos) (by exact_mod_cast card_aut_gE6I2_le)

theorem genusE6I2_mass : ∑ i, ((Nat.card (Aut (genusE6I2 i)) : ℝ))⁻¹ =
    Siegel.mass (ofMatrixZ g3I7) := by
  refine le_antisymm (sum_inv_card_aut_le_mass posDef_g3I7 genusE6I2 genusE6I2_sameGenus
      genusE6I2_distinct) ?_
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => genusE6I2_bound i)
  rw [mass_g3I7, Fin.sum_univ_two]
  norm_num

/-- **The genus of `⟨3⟩ ⊥ I₇` is `{⟨3⟩ ⊥ I₇, E₆ ⊥ I₂}`.** -/
theorem genusClasses_g3I7 : genusClasses (ofMatrixZ g3I7) =
    Set.range fun i => classOf (genusE6I2 i) :=
  genusClasses_eq_of_sum_eq_mass posDef_g3I7 genusE6I2 genusE6I2_sameGenus
      genusE6I2_distinct genusE6I2_mass

/-! ### The local–global statement -/

/-- `⟨3⟩ ⊥ I₇` as a lattice. -/
abbrev lattice3I7 : GramLattice (Fin (1 + 7)) :=
  orthogonalSumFin (diagonalLatticeFin ![3]) (standardLattice 7)

theorem lattice3I7_gram : lattice3I7.gram = g3I7 := by decide +kernel

theorem g3I7_transpose : g3I7ᵀ = g3I7 := by decide +kernel

theorem gE6I2_transpose : gE6I2ᵀ = gE6I2 := by decide +kernel

/-- **Representation by the genus of `⟨3⟩ ⊥ I₇`**: a lattice represented by `⟨3⟩ ⊥ I₇` over every
`ℤ_p` is represented by `⟨3⟩ ⊥ I₇` or by `E₆ ⊥ I₂`. -/
theorem represents_3I7_or_E6I2 {v : ℕ} (ℓ : GramLattice (Fin v))
    (h : ∀ p : ℕ, p.Prime → LocallyRepresents g3I7 ℓ.gram p) :
    (∃ X : Matrix (Fin 8) (Fin v) ℤ, Xᵀ * g3I7 * X = ℓ.gram) ∨
      ∃ X : Matrix (Fin 8) (Fin v) ℤ, Xᵀ * gE6I2 * X = ℓ.gram := by
  have hloc : ∀ (p : ℕ) [Fact p.Prime], Watson1963.RepOver ℤ_[p] (ofMatrixZ g3I7)
      (ofMatrixZ ℓ.gram) :=
    fun p _ => representsOver_of_locallyRepresents lattice3I7 (Equiv.refl _) g3I7
      (by rw [lattice3I7_gram]; rfl) ℓ p
      (by rw [lattice3I7_gram]; exact h p Fact.out)
  obtain ⟨f', hg, hr⟩ := Watson1963.exists_sameGenus_rep posDef_g3I7 (posDef_ofMatrixZ ℓ) hloc
  obtain ⟨i, hi⟩ := exists_intEquiv_of_sum_eq_mass posDef_g3I7 genusE6I2 genusE6I2_sameGenus
    genusE6I2_distinct genusE6I2_mass hg
  fin_cases i
  · exact Or.inl (matrix_of_represents g3I7_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))
  · exact Or.inr (matrix_of_represents gE6I2_transpose ℓ
      (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm hi) hr))

end KimKimOh.E6I2
