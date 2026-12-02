import KimKimOh.Classification.Sufficiency7.A2I8Case
import KimKimOh.Classification.Sufficiency7.A2I8Data
import KimKimOh.Classification.Sufficiency6.Code

/-!
# Sublattices of `A₂ ⊥ I₈` of rank 7

A representation `X` of `S` by `A₂ ⊥ I₈` (`Xᵀ (block 1) X = S.gram`), with `I₈` part `Z`, gives one
of `E₇g ⊥ I₇` (`represents_of_A2I8`) except in one case (`HardCase7`):
* a word `w` of weight `1 ≤ k ≤ 6` in the annihilator of `Z` modulo 2: after a permutation of the
  rows (`normalize`), the case `(2, k)` of `A2I8Data`;
* otherwise the annihilator modulo 2 is `{0, w}` with `weight w ∈ {7, 8}` (`code_seven`). A vector
  of the annihilator modulo 3 with `k < 8` nonzero entries gives, after a signed permutation, the
  case `(3, k)`; if every nonzero vector has full support, the annihilator modulo 3 is `{0, ±v}`
  (`annihilator3_eq_of_full`), and after a signed permutation the column sums of `Z` are
  `≡ 0 (mod 3)`. If `weight w = 8` they are also even: the case `(6, 8)`. If `weight w = 7`:
  `HardCase7`.
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

open EvenCoords Classification.Sufficiency6 Classification.Sufficiency8

/-! ### Normalizing a vector of the annihilator -/

/-- A permutation moving a set of coordinates to the front. -/
theorem exists_perm_front {m : ℕ} (S : Finset (Fin m)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ a, ((σ a : ℕ) < S.card ↔ a ∈ S) := by
  classical
  have hc : Fintype.card {a // a ∉ S} = m - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hm : S.card + (m - S.card) = m := by
    have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
  let e2 : {a // a ∉ S} ≃ Fin (m - S.card) := Fintype.equivFinOfCardEq hc
  refine ⟨(Equiv.sumCompl (· ∈ S)).symm.trans ((S.equivFin.sumCongr e2).trans
    (finSumFinEquiv.trans (finCongr hm))), fun a => ?_⟩
  by_cases ha : a ∈ S
  · simp [Equiv.sumCompl_symm_apply_of_pos ha, ha]
  · simp [Equiv.sumCompl_symm_apply_of_neg ha, ha]

/-- **Normalizing** a vector `v` of the annihilator modulo `p` with entries `0, ±1`: a signed
permutation of the rows of `Z` turns it into `standardK k`, `k` the number of nonzero entries. -/
theorem normalize {n p : ℕ} [Fact p.Prime] (Z : Matrix (Fin 8) (Fin n) ℤ) (v : Fin 8 → ZMod p)
    (hv : ∀ j, ∑ a, v a * (Z a j : ZMod p) = 0) (hv1 : ∀ a, v a = 0 ∨ v a = 1 ∨ v a = -1) :
    ∃ (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℤ), (∀ a, ε a * ε a = 1) ∧
      ∀ j, (p : ℤ) ∣ ∑ b, standardK (Finset.univ.filter fun a => v a ≠ 0).card b *
        (ε (σ.symm b) * Z (σ.symm b) j) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_front (Finset.univ.filter fun a => v a ≠ 0)
  set k := (Finset.univ.filter fun a => v a ≠ 0).card
  let ε : Fin 8 → ℤ := fun a => if v a = 1 then 1 else if v a = -1 then -1 else 1
  refine ⟨σ, ε, fun a => ?_, fun j => ?_⟩
  · simp only [ε]; split_ifs <;> norm_num
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Equiv.sum_comp σ]
    push_cast
    simp only [Equiv.symm_apply_apply]
    rw [← hv j]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hk := hσ a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [standardK, ε]
    rcases hv1 a with h | h | h
    · have : ¬ (σ a : ℕ) < k := fun h' => hk.mp h' h
      simp [this, h]
    · have : (σ a : ℕ) < k := hk.mpr (by rw [h]; exact one_ne_zero)
      simp [this, h]
    · rcases eq_or_ne (v a) 1 with h1 | h1
      · have : (σ a : ℕ) < k := hk.mpr (by rw [h1]; exact one_ne_zero)
        simp [this, h1]
      · have h1' : (-1 : ZMod p) ≠ 1 := by rw [← h]; exact h1
        have : (σ a : ℕ) < k := hk.mpr (by rw [h]; exact neg_ne_zero.mpr one_ne_zero)
        simp [this, h, h1']

/-- Moving the rows of the `I₈` part by a signed permutation. -/
def moveRows {n : ℕ} (X : Matrix (Fin (2 + 8)) (Fin n) ℤ) (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℤ) :
    Matrix (Fin (2 + 8)) (Fin n) ℤ :=
  Matrix.of fun r j => Fin.addCases (m := 2) (n := 8) (fun a => X (Fin.castAdd 8 a) j)
    (fun b => ε (σ.symm b) * X (Fin.natAdd 2 (σ.symm b)) j) r

theorem moveRows_gram {n : ℕ} (X : Matrix (Fin (2 + 8)) (Fin n) ℤ) (σ : Equiv.Perm (Fin 8))
    (ε : Fin 8 → ℤ) (hε : ∀ a, ε a * ε a = 1) :
    (moveRows X σ ε)ᵀ * block 1 * moveRows X σ ε = Xᵀ * block 1 * X := by
  ext i j
  rw [block_apply, block_apply]
  have e1 : (Matrix.of fun (a : Fin 2) (l : Fin n) => moveRows X σ ε (Fin.castAdd 8 a) l) =
      Matrix.of fun (a : Fin 2) (l : Fin n) => X (Fin.castAdd 8 a) l := by
    ext a l; simp [moveRows]
  have e2 : (Matrix.of fun (a : Fin 8) (l : Fin n) => moveRows X σ ε (Fin.natAdd 2 a) l) =
      Matrix.of fun (b : Fin 8) (l : Fin n) =>
        ε (σ.symm b) * (Matrix.of fun (a : Fin 8) (l : Fin n) => X (Fin.natAdd 2 a) l)
            (σ.symm b) l := by
    ext a l; simp [moveRows]
  rw [e1, e2, Matrix.mul_one, Matrix.mul_one, gram_signPerm _ σ ε hε]

theorem moveRows_natAdd {n : ℕ} (X : Matrix (Fin (2 + 8)) (Fin n) ℤ) (σ : Equiv.Perm (Fin 8))
    (ε : Fin 8 → ℤ) (b : Fin 8) (j : Fin n) :
    moveRows X σ ε (Fin.natAdd 2 b) j = ε (σ.symm b) * X (Fin.natAdd 2 (σ.symm b)) j := by
  simp [moveRows]

/-! ### The code modulo 2 -/

/-- The annihilator modulo 2 of `ℤ^{8×n}` (`n ≤ 7`): a word of weight 1 to 6, or `{0, w}` with
`weight w ≥ 7`. -/
theorem code_seven {n : ℕ} (hn : n ≤ 7) (Z : Matrix (Fin 8) (Fin n) ℤ) :
    (∃ w ∈ annihilator Z, 1 ≤ weight w ∧ weight w ≤ 6) ∨ ∃ w ∈ annihilator Z,
    7 ≤ weight w ∧ ∀ u ∈ annihilator Z, u = 0 ∨ u = w := by
  classical
  by_cases H : ∃ w ∈ annihilator Z, 1 ≤ weight w ∧ weight w ≤ 6
  · exact Or.inl H
  right
  push Not at H
  have hc : 2 ≤ (annihilator Z).card := by
    have := card_annihilator Z
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (8 - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := this
  obtain ⟨w, hw, hw0⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := {0}) (t := annihilator Z) (by simp; omega)
  simp only [Finset.mem_singleton] at hw0
  have h7 : ∀ u ∈ annihilator Z, u ≠ 0 → 7 ≤ weight u := fun u hu h0 => by
    have := weight_pos h0
    by_contra h; exact absurd (H u hu (by omega)) (by omega)
  refine ⟨w, hw, h7 w hw hw0, fun u hu => ?_⟩
  by_contra hc
  push Not at hc
  have huw : u + w ≠ 0 := fun h => hc.2 (add_eq_zero_iff2.mp h)
  have a1 := weight_add u w
  have a2 := weight_add_le u w
  have := h7 u hu hc.1
  have := h7 w hw hw0
  have := weight_pos huw
  have := H _ (add_mem_annihilator hu hw) (weight_pos huw)
  omega

end KimKimOh.Classification.Sufficiency7
