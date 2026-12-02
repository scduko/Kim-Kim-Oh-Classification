import KimKimOh.Classification.Sufficiency7.A2I8Branch

/-!
# Sublattices of `A₂ ⊥ I₈` of rank 7: the case analysis

`represents_of_A2I8`: every lattice `S` of rank 7 represented by `A₂ ⊥ I₈` is represented by
`E₇g ⊥ I₇`, given the remaining case `HardCase7` (the annihilator of the `I₈` part is `{0, ±v}` with
`v` of full support modulo 3, and `{0, w}` with `weight w = 7` modulo 2). See `A2I8Branch.lean`.
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

open EvenCoords Classification.Sufficiency6 Classification.Sufficiency8

/-- The `I₈` part of a representation by `A₂ ⊥ I₈`. -/
def partI8 {n : ℕ} (X : Matrix (Fin (2 + 8)) (Fin n) ℤ) : Matrix (Fin 8) (Fin n) ℤ :=
  Matrix.of fun a j => X (Fin.natAdd 2 a) j

/-- **The remaining case** (Oh, proof of Theorem 3.3: `l(I₈) → A₇ 72[3 1/8]`, `i = 1`). -/
def HardCase7 : Prop :=
  ∀ (S : GramLattice (Fin 7)) (X : Matrix (Fin (2 + 8)) (Fin 7) ℤ), Xᵀ * block 1 * X = S.gram →
    (∃ v ∈ annihilatorP 3 (partI8 X), (∀ a, v a ≠ 0) ∧ ∀ u ∈ annihilatorP 3 (partI8 X),
    u = 0 ∨ u = v ∨ u = -v) →
    (∃ w ∈ annihilator (partI8 X), weight w = 7 ∧ ∀ u ∈ annihilator (partI8 X), u = 0 ∨ u = w) →
    (orthogonalSumFin gluedE7 (standardLattice 7)).Represents S

theorem card_support_pos {m p : ℕ} {v : Fin m → ZMod p} (h : v ≠ 0) :
    1 ≤ (Finset.univ.filter fun a => v a ≠ 0).card := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  exact Finset.card_pos.mpr ⟨a, by simpa using ha⟩

theorem card_support_le {m p : ℕ} {v : Fin m → ZMod p} {a : Fin m} (h : v a = 0) :
    (Finset.univ.filter fun b => v b ≠ 0).card ≤ m - 1 := by
  have : (Finset.univ.filter fun b => v b ≠ 0) ⊆ Finset.univ.erase a := by
    intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Finset.mem_erase.mpr ⟨fun hab => hb (hab ▸ h), Finset.mem_univ _⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem vals_two (w : Fin 8 → ZMod 2) (a : Fin 8) : w a = 0 ∨ w a = 1 ∨ w a = -1 := by
  rcases zmod2_cases (w a) with h | h <;> simp [h]

theorem vals_three (v : Fin 8 → ZMod 3) (a : Fin 8) : v a = 0 ∨ v a = 1 ∨ v a = -1 := by
  rcases zmod3_cases (v a) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by rw [h]; decide))

/-- **Sublattices of `A₂ ⊥ I₈` of rank 7** are represented by `E₇g ⊥ I₇`, given `HardCase7`. -/
theorem represents_of_A2I8 (H : HardCase7) (S : GramLattice (Fin 7))
    (X : Matrix (Fin (2 + 8)) (Fin 7) ℤ)
    (hX : Xᵀ * block 1 * X = S.gram) : (orthogonalSumFin gluedE7
    (standardLattice 7)).Represents S := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Z := partI8 X with hZdef
  rcases code_seven le_rfl Z with ⟨w, hw, h1, h6⟩ | ⟨w, hw, h7, hU⟩
  · -- a word of weight 1 to 6: the cases `(2, k)`
    obtain ⟨σ, ε, hε, hdiv⟩ := normalize (p := 2) Z w (mem_annihilator.mp hw) (vals_two w)
    have hX' := (moveRows_gram X σ ε hε).trans hX
    have hZ' : ∀ j, ((2 : ℕ) : ℤ) ∣ ∑ b,
        standardK (weight w) b * moveRows X σ ε (Fin.natAdd 2 b) j := by
      intro j; simpa only [moveRows_natAdd, weight, hZdef, partI8, of_apply] using hdiv j
    push_cast at hZ'
    obtain ⟨k, hk⟩ : ∃ k, weight w = k := ⟨_, rfl⟩
    rw [hk] at hZ' h1 h6
    interval_cases k
    · exact represents_of_case S _ hX' 2 (by norm_num) _ _ _ _ _ nC_mC2_1 mC2_1_mod fC2_1_gram hZ'
    · exact represents_of_case S _ hX' 2 (by norm_num) _ _ _ _ _ nC_mC2_2 mC2_2_mod fC2_2_gram hZ'
    · exact represents_of_case S _ hX' 2 (by norm_num) _ _ _ _ _ nC_mC2_3 mC2_3_mod fC2_3_gram hZ'
    · exact represents_of_case S _ hX' 2 (by norm_num) _ _ _ _ _ nC_mC2_4 mC2_4_mod fC2_4_gram hZ'
    · exact represents_of_case S _ hX' 2 (by norm_num) _ _ _ _ _ nC_mC2_5 mC2_5_mod fC2_5_gram hZ'
    · exact represents_of_case S _ hX' 2 (by norm_num) _ _ _ _ _ nC_mC2_6 mC2_6_mod fC2_6_gram hZ'
  · have hc3 : 3 ≤ (annihilatorP 3 Z).card := by simpa using card_annihilatorP 3 Z
    obtain ⟨v, hv, hv0⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := {0}) (t := annihilatorP 3 Z)
      (by simp; omega)
    simp only [Finset.mem_singleton] at hv0
    by_cases hpart : ∃ v ∈ annihilatorP 3 Z, v ≠ 0 ∧ ∃ a, v a = 0
    · -- a vector with `k < 8` nonzero entries: the cases `(3, k)`
      obtain ⟨v, hv, hv0, a0, ha0⟩ := hpart
      obtain ⟨σ, ε, hε, hdiv⟩ := normalize (p := 3) Z v (mem_annihilatorP.mp hv) (vals_three v)
      have hX' := (moveRows_gram X σ ε hε).trans hX
      have hk1 := card_support_pos hv0
      have hk7 := card_support_le ha0
      obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter fun a => v a ≠ 0).card = k := ⟨_, rfl⟩
      have hZ' : ∀ j, ((3 : ℕ) : ℤ) ∣ ∑ b, standardK k b * moveRows X σ ε (Fin.natAdd 2 b) j := by
        intro j; rw [← hk]; simpa only [moveRows_natAdd, hZdef, partI8, of_apply] using hdiv j
      push_cast at hZ'
      rw [hk] at hk1 hk7
      interval_cases k
      · exact represents_of_case S _ hX' 3 (by norm_num) _ _ _ _ _ nC_mC3_1 mC3_1_mod fC3_1_gram hZ'
      · exact represents_of_case S _ hX' 3 (by norm_num) _ _ _ _ _ nC_mC3_2 mC3_2_mod fC3_2_gram hZ'
      · exact represents_of_case S _ hX' 3 (by norm_num) _ _ _ _ _ nC_mC3_3 mC3_3_mod fC3_3_gram hZ'
      · exact represents_of_case S _ hX' 3 (by norm_num) _ _ _ _ _ nC_mC3_4 mC3_4_mod fC3_4_gram hZ'
      · exact represents_of_case S _ hX' 3 (by norm_num) _ _ _ _ _ nC_mC3_5 mC3_5_mod fC3_5_gram hZ'
      · exact represents_of_case S _ hX' 3 (by norm_num) _ _ _ _ _ nC_mC3_6 mC3_6_mod fC3_6_gram hZ'
      · exact represents_of_case S _ hX' 3 (by norm_num) _ _ _ _ _ nC_mC3_7 mC3_7_mod fC3_7_gram hZ'
    · push Not at hpart
      have hfull : ∀ u ∈ annihilatorP 3 Z, u ≠ 0 → ∀ a, u a ≠ 0 := hpart
      have hU3 := annihilator3_eq_of_full (m := 7) hfull hv hv0
      have hw8 := weight_le w
      rcases (show weight w = 7 ∨ weight w = 8 by omega) with h | h
      · exact H S X hX ⟨v, hv, hfull v hv hv0, hU3⟩ ⟨w, hw, h, hU⟩
      · -- `weight w = 8`: the column sums are even and `≡ 0 (mod 3)`: the case `(6, 8)`
        obtain rfl := eq_one_of_weight (m := 8) h
        obtain ⟨σ, ε, hε, hdiv⟩ := normalize (p := 3) Z v (mem_annihilatorP.mp hv) (vals_three v)
        have hX' := (moveRows_gram X σ ε hε).trans hX
        have hk : (Finset.univ.filter fun a => v a ≠ 0).card = 8 := by
          rw [Finset.filter_true_of_mem (fun a _ => hfull v hv hv0 a), Finset.card_univ,
              Fintype.card_fin]
        have hZ' : ∀ j, (6 : ℤ) ∣ ∑ b, standardK 8 b * moveRows X σ ε (Fin.natAdd 2 b) j := by
          intro j
          have h3 : (3 : ℤ) ∣ ∑ b, standardK 8 b * moveRows X σ ε (Fin.natAdd 2 b) j := by
            have := hdiv j; rw [hk] at this
            simpa only [moveRows_natAdd, hZdef, partI8, of_apply, Nat.cast_ofNat] using this
          have h2 : (2 : ℤ) ∣ ∑ b, standardK 8 b * moveRows X σ ε (Fin.natAdd 2 b) j := by
            refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
            have hw2 := (mem_annihilator.mp hw) j
            simp only [one_mul] at hw2
            rw [← hw2, ← Equiv.sum_comp σ]
            push_cast
            refine Finset.sum_congr rfl fun a _ => ?_
            have he : ((ε a : ℤ) : ZMod 2) = 1 := by
              rcases Int.eq_one_or_neg_one_of_mul_eq_one (hε a) with h | h <;> rw [h] <;> rfl
            simp [moveRows_natAdd, standardK, he, Z, partI8]
          exact IsCoprime.mul_dvd (by norm_num [Int.isCoprime_iff_gcd_eq_one]) h2 h3
        exact represents_of_case S _ hX' 6 (by norm_num) _ _ _ _ _ nC_mC6_8 mC6_8_mod fC6_8_gram hZ'

end KimKimOh.Classification.Sufficiency7
