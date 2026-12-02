import KimKimOh.UniversalityCriteria.Rows12

/-!
# Sufficiency (§4): a lattice representing a member of every row contains a rank-6 universal one

Let `L` represent a member of each of the six rows of Table 1, and write `L ≅ I_k ⊥ H` with `H`
unit-free (`exists_units_split`). Then `L` contains a lattice of `Classification.list3`, the eleven
3-universal lattices of rank 6 (`represents_list3_of_rows`):

* row 1 gives `k ≥ 3` (`three_le_of_represents_I3`), and `k ≥ 6` gives `I₆`;
* `k = 5` (`sufficiency_5`): row 6 and Lemma 3.2 give a vector of norm 2 or 3 in `H`;
* `k = 4` (`sufficiency_4`): row 5 gives a root `a` of `H`; row 3 puts `⟨3, 3⟩` in `I₃ ⊥ H`, so `H`
  has a vector `y` of norm 2 or 3 other than `0, ±a` (`not_represents_33`); by Cauchy–Schwarz and
  the absence of units, `|(a, y)| ≤ 1`, and `a, ±y` span `[2, p, d]` with `p ∈ {0, 1}`,
  `d ∈ {2, 3}`;
* `k = 3` (`sufficiency_3`): row 2 gives a copy `R` of `A₂` in `H` (`step_A2`); row 4 gives a vector
  of norm at most 3 outside `R` (`short_outside`), for otherwise the test of row 4 would lie in
  `I₃ ⊥ P₄ ⊥ ⟨4⟩`, against Lemma 3.2; a shortest vector `z` of its coset modulo `R` pairs with the
  roots of `R` as in (4) (`a2_extend`), so `R` and `z` span `A₂ ⊥ ⟨d⟩` or `P_d`, `d ∈ {2, 3}`.

Hence `L` is 3-universal as soon as the lattices of `Classification.list3` are
(`universal_of_rows`).
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

set_option maxRecDepth 10000

/-! ### The lattices of `Classification.list3` inside the standard hosts -/

/-- If `H` represents `S`, then `I_k ⊥ H` represents `I_k ⊥ S` (indexed by `Fin (k + s)`). -/
theorem host_represents {k m s : ℕ} (H : GramLattice (Fin m)) (S : GramLattice (Fin s))
    (h : H.Represents S) : ((standardLattice k).orthogonalSum H).Represents
    (orthogonalSumFin (standardLattice k) S) :=
  (Represents.orthogonalSum_right (standardLattice k) h).trans
      (isometric_orthogonalSumFin (standardLattice k) S).represents

theorem list3_I6 : ∃ M ∈ Classification.list3, (standardLattice 6).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (standardLattice 5),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩,
    1, by decide +kernel⟩

theorem list3_I5_2 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 5) (ofGram1 2 (by norm_num))).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (diagonalLatticeFin ![1, 1, 1, 1, 2]),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩,
    1, by decide +kernel⟩

theorem list3_I5_3 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 5) (ofGram1 3 (by norm_num))).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (diagonalLatticeFin ![1, 1, 1, 1, 3]),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩,
    1, by decide +kernel⟩

theorem list3_I4_22 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 4) (diagonalLatticeFin ![2, 2])).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (diagonalLatticeFin ![1, 1, 1, 2, 2]),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩,
    1, by decide +kernel⟩

theorem list3_I4_23 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 4) (diagonalLatticeFin ![2, 3])).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (diagonalLatticeFin ![1, 1, 1, 2, 3]),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩,
    1, by decide +kernel⟩

theorem list3_I4_A2 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 4) rootA2).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (orthogonalSumFin (standardLattice 3) rootA2),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩,
    1, by decide +kernel⟩

theorem list3_I4_213 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 4) bracket213).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (orthogonalSumFin (standardLattice 3) bracket213),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩,
    1, by decide +kernel⟩

/-- The permutation taking `I₃ ⊥ A₂ ⊥ ⟨d⟩` to `⟨1⟩ ⊥ ⟨1, 1, d⟩ ⊥ A₂`. -/
def permA2d : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1;
    0, 0, 0, 1, 0, 0]

theorem list3_I3_A2_2 :
    ∃ M ∈ Classification.list3, (orthogonalSumFin (standardLattice 3)
    (orthogonalSumFin rootA2 (ofGram1 2 (by norm_num)))).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (orthogonalSumFin (diagonalLatticeFin ![1, 1, 2]) rootA2),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩, permA2d, by decide +kernel⟩

theorem list3_I3_A2_3 :
    ∃ M ∈ Classification.list3, (orthogonalSumFin (standardLattice 3)
    (orthogonalSumFin rootA2 (ofGram1 3 (by norm_num)))).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (orthogonalSumFin (diagonalLatticeFin ![1, 1, 3]) rootA2),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩, permA2d, by decide +kernel⟩

theorem list3_I3_P2 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 3) bracket21212).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (orthogonalSumFin (standardLattice 2) bracket21212),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩, 1, by decide +kernel⟩

theorem list3_I3_P3 : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice 3) bracket21213).Represents M :=
  ⟨orthogonalSumFin (standardLattice 1) (orthogonalSumFin (standardLattice 2) bracket21213),
    List.mem_map.mpr ⟨_, by simp [Classification.list2], rfl⟩, 1, by decide +kernel⟩

/-- From a representation of `S` by `H` and of a member of `Classification.list3` by `I_k ⊥ S`. -/
theorem list3_of_host {k m s : ℕ} (H : GramLattice (Fin m)) (S : GramLattice (Fin s))
    (h : H.Represents S) (hS : ∃ M ∈ Classification.list3,
    (orthogonalSumFin (standardLattice k) S).Represents M) :
    ∃ M ∈ Classification.list3, ((standardLattice k).orthogonalSum H).Represents M := by
  obtain ⟨M, hM, hrep⟩ := hS
  exact ⟨M, hM, (host_represents H S h).trans hrep⟩

/-! ### Row 1: at least three unit directions -/

theorem three_le_of_represents_I3 {k m : ℕ} (H : GramLattice (Fin m)) (hH : NoUnit H)
    (h : ((standardLattice k).orthogonalSum H).Represents testI3) : 3 ≤ k := by
  have h1 : ((standardLattice k).orthogonalSum H).Represents
      ((standardLattice 3).orthogonalSum (standardLattice 0)) :=
    h.trans (testI3_isometric.trans
      (isometric_orthogonalSum_rank_zero (standardLattice 3) (standardLattice 0)).symm).represents
  exact (represents_complement 3 H hH (standardLattice 0) h1).1

/-! ### Five unit directions -/

/-- **Five unit directions.** Row 6 and Lemma 3.2 give `min H < 4`, so `L ⊇ I₅ ⊥ ⟨d⟩` with
`d = 2` or `3`. -/
theorem sufficiency_5 {m : ℕ} (H : GramLattice (Fin m)) (hH : NoUnit H)
    (h6 : ∃ T ∈ testRow3_6, ((standardLattice 5).orthogonalSum H).Represents T) :
    ∃ M ∈ Classification.list3, ((standardLattice 5).orthogonalSum H).Represents M := by
  obtain ⟨T, hT, hrep⟩ := h6
  have hmin : ¬ MinimumGe 4 H := fun hK => exclusion6 T hT m H hK hrep
  unfold MinimumGe at hmin
  push Not at hmin
  obtain ⟨y, hy0, hy⟩ := hmin
  have hpos := H.quadraticForm_pos hy0
  have h1 := hH y
  have hd : H.quadraticForm y = 2 ∨ H.quadraticForm y = 3 := by omega
  rcases hd with h2 | h3
  · exact list3_of_host H _ (represents_unary H (by norm_num) h2) list3_I5_2
  · exact list3_of_host H _ (represents_unary H (by norm_num) h3) list3_I5_3

/-! ### Four unit directions -/

theorem test133_isometric : test133.Isometric (orthogonalSumFin (standardLattice 1) diagonal33) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

theorem gram_diagonal22 : (diagonalLatticeFin ![2, 2]).gram = !![2, 0; 0, 2] := by decide +kernel

theorem gram_diagonal23 : (diagonalLatticeFin ![2, 3]).gram = !![2, 0; 0, 3] := by decide +kernel

theorem gram_bracket213 : bracket213.gram = !![2, 1; 1, 3] := rfl

/-- **Four unit directions.** Row 5 gives a root `a` of `H`, and row 3 a second vector of norm 2
or 3; together they span `[2, p, d]` with `p ∈ {0, 1}` and `d ∈ {2, 3}`. -/
theorem sufficiency_4 {m : ℕ} (H : GramLattice (Fin m)) (hH : NoUnit H)
    (h3 : ((standardLattice 4).orthogonalSum H).Represents test133)
    (h5 : ∃ T ∈ testRow3_5, ((standardLattice 4).orthogonalSum H).Represents T) :
    ∃ M ∈ Classification.list3, ((standardLattice 4).orthogonalSum H).Represents M := by
  -- a root
  obtain ⟨T, hT, hrep⟩ := h5
  have hmin : ¬ MinimumGe 3 H := fun hK => exclusion5 T hT m H hK hrep
  unfold MinimumGe at hmin
  push Not at hmin
  obtain ⟨a, ha0, ha⟩ := hmin
  have ha2 : H.quadraticForm a = 2 := by
    have := H.quadraticForm_pos ha0
    have := hH a
    omega
  -- `⟨3, 3⟩` in `I₃ ⊥ H`
  have h33 : ((standardLattice 3).orthogonalSum H).Represents diagonal33 := by
    have h1 : ((standardLattice 4).orthogonalSum H).Represents
        ((standardLattice 1).orthogonalSum diagonal33) :=
      h3.trans (test133_isometric.trans (isometric_orthogonalSumFin (standardLattice 1)
          diagonal33).symm).represents
    obtain ⟨k', hk', h2⟩ := represents_complement_one H hH diagonal33 h1
    obtain rfl : k' = 3 := by omega
    exact h2
  -- a second short vector
  have hex : ∃ y, H.quadraticForm y ≤ 3 ∧ ∀ s : ℤ, s ∈ [(-1 : ℤ), 0, 1] → y ≠ s • a := by
    by_contra hno
    push Not at hno
    exact not_represents_33 H a ha2 hno h33
  obtain ⟨y, hy3, hya⟩ := hex
  have hy0 : y ≠ 0 := fun h => hya 0 (by simp) (by rw [h, zero_smul])
  have hy1 : y ≠ a := fun h => hya 1 (by simp) (by rw [h, one_smul])
  have hym : y ≠ -a := fun h => hya (-1) (by simp) (by rw [h, neg_smul, one_smul])
  have hd : H.quadraticForm y = 2 ∨ H.quadraticForm y = 3 := by
    have := H.quadraticForm_pos hy0
    have := hH y
    omega
  -- the pairing with the root
  have hcs := bilinearForm_sq_le H a y
  have hminus : H.quadraticForm (y - a) =
      H.quadraticForm y - 2 * H.bilinearForm a y + H.quadraticForm a := by
    simp only [quadraticForm, bilinearForm_sub_left, bilinearForm_sub_right,
        H.bilinearForm_comm y a]
    ring
  have hplus : H.quadraticForm (y + a) =
      H.quadraticForm y + 2 * H.bilinearForm a y + H.quadraticForm a := by
    simp only [quadraticForm, bilinearForm_add_left, bilinearForm_add_right,
        H.bilinearForm_comm y a]
    ring
  have hp2 : H.bilinearForm a y ≠ 2 := by
    intro hp
    rw [hp, ha2] at hminus
    rcases hd with h | h
    · exact hy1 (sub_eq_zero.mp ((H.quadraticForm_eq_zero_iff).mp (by rw [hminus, h]; norm_num)))
    · exact hH (y - a) (by rw [hminus, h]; norm_num)
  have hpm2 : H.bilinearForm a y ≠ -2 := by
    intro hp
    rw [hp, ha2] at hplus
    rcases hd with h | h
    · exact hym (eq_neg_of_add_eq_zero_left
        ((H.quadraticForm_eq_zero_iff).mp (by rw [hplus, h]; norm_num)))
    · exact hH (y + a) (by rw [hplus, h]; norm_num)
  have hp : H.bilinearForm a y = -1 ∨ H.bilinearForm a y = 0 ∨ H.bilinearForm a y = 1 := by
    have h6 : H.bilinearForm a y ^ 2 ≤ 6 := by
      rw [ha2] at hcs
      linarith
    have hlo : -2 ≤ H.bilinearForm a y := by nlinarith
    have hhi : H.bilinearForm a y ≤ 2 := by nlinarith
    omega
  have haa : H.bilinearForm a a = 2 := ha2
  rcases hd with hy2 | hy3'
  · have hyy : H.bilinearForm y y = 2 := hy2
    rcases hp with hp | hp | hp
    · exact list3_of_host H _ (represents_rank2 H rootA2 rootA2_gram a y haa hp hyy) list3_I4_A2
    · exact list3_of_host H _ (represents_rank2 H _ gram_diagonal22 a y haa hp hyy) list3_I4_22
    · refine list3_of_host H _ (represents_rank2 H rootA2 rootA2_gram a (-y) haa ?_ ?_) list3_I4_A2
      · rw [bilinearForm_neg_right, hp]
      · rw [bilinearForm_neg_left, bilinearForm_neg_right, hyy]
        norm_num
  · have hyy : H.bilinearForm y y = 3 := hy3'
    rcases hp with hp | hp | hp
    · refine list3_of_host H _ (represents_rank2 H bracket213 gram_bracket213 a (-y) haa ?_
        ?_) list3_I4_213
      · rw [bilinearForm_neg_right, hp]
        norm_num
      · rw [bilinearForm_neg_left, bilinearForm_neg_right, hyy]
        norm_num
    · exact list3_of_host H _ (represents_rank2 H _ gram_diagonal23 a y haa hp hyy) list3_I4_23
    · exact list3_of_host H _ (represents_rank2 H bracket213 gram_bracket213 a y haa hp
        hyy) list3_I4_213

/-! ### Three unit directions: a copy of `A₂` and a third vector -/

section A2

variable {κ : Type*} [Fintype κ] (H : GramLattice κ) {α β : κ → ℤ}

/-- The pairings of integer combinations of two roots `α, β` with `(α, β) = -1`. -/
theorem bilinearForm_combination (haa : H.bilinearForm α α = 2) (hab : H.bilinearForm α β = -1)
    (hbb : H.bilinearForm β β = 2)
    (c₀ c₁ d₀ d₁ : ℤ) : H.bilinearForm (c₀ • α + c₁ • β) (d₀ • α + d₁ • β) =
      2 * c₀ * d₀ - c₀ * d₁ - c₁ * d₀ + 2 * c₁ * d₁ := by
  simp only [bilinearForm_add_left, bilinearForm_add_right, bilinearForm_smul_left,
    bilinearForm_smul_right, H.bilinearForm_comm β α, haa, hab,
    hbb]
  ring

/-- **(4).** If `z` is shortest in its coset modulo `ℤα + ℤβ`, its pairings `p, q` with `α, β`
satisfy `|p|, |q|, |p + q| ≤ 1`: compare `z` with `z ± r` for the six roots `r`. -/
theorem a2_pairings {z : κ → ℤ} (haa : H.bilinearForm α α = 2) (hab : H.bilinearForm α β = -1)
    (hbb : H.bilinearForm β β = 2)
    (hmin : ∀ c₀ c₁ : ℤ, H.quadraticForm z ≤ H.quadraticForm (z - (c₀ • α + c₁ • β))) :
    (-1 ≤ H.bilinearForm z α ∧ H.bilinearForm z α ≤ 1) ∧
      (-1 ≤ H.bilinearForm z β ∧ H.bilinearForm z β ≤ 1) ∧
      (-1 ≤ H.bilinearForm z α + H.bilinearForm z β ∧
      H.bilinearForm z α + H.bilinearForm z β ≤ 1) := by
  have key : ∀ c₀ c₁ : ℤ, H.quadraticForm (z - (c₀ • α + c₁ • β)) =
      H.quadraticForm z - 2 * (c₀ * H.bilinearForm z α + c₁ * H.bilinearForm z β) +
        (2 * c₀ * c₀ - 2 * c₀ * c₁ + 2 * c₁ * c₁) := by
    intro c₀ c₁
    simp only [quadraticForm, bilinearForm_sub_left, bilinearForm_sub_right, bilinearForm_add_left,
      bilinearForm_add_right, bilinearForm_smul_left,
      bilinearForm_smul_right, H.bilinearForm_comm α z, H.bilinearForm_comm β z,
      H.bilinearForm_comm β α, haa, hab, hbb]
    ring
  have h1 := hmin 1 0
  have h2 := hmin (-1) 0
  have h3 := hmin 0 1
  have h4 := hmin 0 (-1)
  have h5 := hmin 1 1
  have h6 := hmin (-1) (-1)
  rw [key] at h1 h2 h3 h4 h5 h6
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The choice of simple roots: for `|p|, |q|, |p + q| ≤ 1` there is a basis
`α' = s₁ α + s₂ β`, `β' = t₁ α + t₂ β` of `ℤα + ℤβ` with `(α', β') = -1`, pairing `0` with `β'`
and `0` or `1` with `α'`. The inverse change of basis is `α = s₁' α' + s₂' β'`,
`β = t₁' α' + t₂' β'`. -/
theorem a2_chamber {p q : ℤ} (hp : -1 ≤ p ∧ p ≤ 1) (hq : -1 ≤ q ∧ q ≤ 1)
    (hpq : -1 ≤ p + q ∧ p + q ≤ 1) :
    ∃ s₁ s₂ t₁ t₂ s₁' s₂' t₁' t₂' : ℤ,
      2 * s₁ * s₁ - s₁ * s₂ - s₂ * s₁ + 2 * s₂ * s₂ = 2 ∧
      2 * s₁ * t₁ - s₁ * t₂ - s₂ * t₁ + 2 * s₂ * t₂ = -1 ∧
      2 * t₁ * t₁ - t₁ * t₂ - t₂ * t₁ + 2 * t₂ * t₂ = 2 ∧
      s₁' * s₁ + s₂' * t₁ = 1 ∧ s₁' * s₂ + s₂' * t₂ = 0 ∧
      t₁' * s₁ + t₂' * t₁ = 0 ∧ t₁' * s₂ + t₂' * t₂ = 1 ∧
      t₁ * p + t₂ * q = 0 ∧ (s₁ * p + s₂ * q = 0 ∨ s₁ * p + s₂ * q = 1) := by
  have hc : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = -1 ∧ q = 0) ∨
      (p = 0 ∧ q = -1) ∨ (p = 1 ∧ q = -1) ∨ (p = -1 ∧ q = 1) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨1, 0, 0, 1, 1, 0, 0, 1, by decide⟩
  · exact ⟨1, 0, 0, 1, 1, 0, 0, 1, by decide⟩
  · exact ⟨0, 1, 1, 0, 0, 1, 1, 0, by decide⟩
  · exact ⟨-1, 0, 0, -1, -1, 0, 0, -1, by decide⟩
  · exact ⟨0, -1, -1, 0, 0, -1, -1, 0, by decide⟩
  · exact ⟨1, 0, -1, -1, 1, 0, -1, -1, by decide⟩
  · exact ⟨0, 1, -1, -1, -1, -1, 1, 0, by decide⟩

/-- A shortest vector `z` of a coset modulo a copy of `A₂`: there are simple roots `α', β'`
spanning the same lattice with `(z, β') = 0` and `(z, α') ∈ {0, 1}`. -/
theorem a2_extend {z : κ → ℤ} (haa : H.bilinearForm α α = 2) (hab : H.bilinearForm α β = -1)
    (hbb : H.bilinearForm β β = 2)
    (hmin : ∀ c₀ c₁ : ℤ, H.quadraticForm z ≤ H.quadraticForm (z - (c₀ • α + c₁ • β))) :
    ∃ α' β' : κ → ℤ, H.bilinearForm α' α' = 2 ∧ H.bilinearForm α' β' = -1 ∧ H.bilinearForm β' β' =
      2 ∧ H.bilinearForm z β' = 0 ∧
      (H.bilinearForm z α' = 0 ∨ H.bilinearForm z α' = 1) ∧
      ∃ s₁' s₂' t₁' t₂' : ℤ, α = s₁' • α' + s₂' • β' ∧ β = t₁' • α' + t₂' • β' := by
  obtain ⟨hp, hq, hpq⟩ := a2_pairings H haa hab hbb hmin
  obtain ⟨s₁, s₂, t₁, t₂, s₁', s₂', t₁', t₂', e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
    a2_chamber hp hq hpq
  refine ⟨s₁ • α + s₂ • β, t₁ • α + t₂ • β, ?_, ?_, ?_, ?_, ?_, s₁', s₂', t₁', t₂', ?_, ?_⟩
  · rw [bilinearForm_combination H haa hab hbb]
    exact e1
  · rw [bilinearForm_combination H haa hab hbb]
    exact e2
  · rw [bilinearForm_combination H haa hab hbb]
    exact e3
  · rw [bilinearForm_add_right, bilinearForm_smul_right, bilinearForm_smul_right]
    exact e8
  · rw [bilinearForm_add_right, bilinearForm_smul_right, bilinearForm_smul_right]
    exact e9
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(α i)) * e4 - β i * e5
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(α i)) * e6 - β i * e7

end A2

/-- Pairings of combinations of three vectors depend only on their Gram matrix. -/
theorem bilinearForm_transport {κ μ : Type*} [Fintype κ] [Fintype μ] (H : GramLattice κ)
    (M : GramLattice μ)
    {α β z : κ → ℤ} {α' β' z' : μ → ℤ} (haa : H.bilinearForm α α = M.bilinearForm α' α')
    (hab : H.bilinearForm α β = M.bilinearForm α' β')
        (hbb : H.bilinearForm β β = M.bilinearForm β' β')
        (hza : H.bilinearForm z α = M.bilinearForm z' α')
    (hzb : H.bilinearForm z β = M.bilinearForm z' β')
        (hzz : H.bilinearForm z z = M.bilinearForm z' z') (c₀ c₁ c₂ d₀ d₁ d₂ : ℤ) :
    H.bilinearForm (c₀ • α + c₁ • β + c₂ • z) (d₀ • α + d₁ • β + d₂ • z) =
      M.bilinearForm (c₀ • α' + c₁ • β' + c₂ • z') (d₀ • α' + d₁ • β' + d₂ • z') := by
  simp only [bilinearForm_add_left, bilinearForm_add_right, bilinearForm_smul_left,
    bilinearForm_smul_right, H.bilinearForm_comm β α,
    H.bilinearForm_comm α z, H.bilinearForm_comm β z, M.bilinearForm_comm β' α',
    M.bilinearForm_comm α' z', M.bilinearForm_comm β' z', haa, hab,
    hbb, hza, hzb, hzz]

/-- A representation by `W ⊥ H` whose `H`-components lie in the span of `α, β, z` moves to
`W ⊥ M` when `α', β', z'` in `M` have the same Gram matrix. -/
theorem move_parts {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (W : GramLattice ι)
    (H : GramLattice κ) (M : GramLattice μ) (T : GramLattice (Fin 3)) {a b c u v w : ℤ}
    (hT : T.gram = !![a, u, v; u, b, w; v, w, c]) {X Y Z : ι → ℤ} {k₁ k₂ k₃ : κ → ℤ}
    (h11 : W.bilinearForm X X + H.bilinearForm k₁ k₁ = a)
        (h22 : W.bilinearForm Y Y + H.bilinearForm k₂ k₂ = b)
    (h33 : W.bilinearForm Z Z + H.bilinearForm k₃ k₃ = c)
        (h12 : W.bilinearForm X Y + H.bilinearForm k₁ k₂ = u)
    (h13 : W.bilinearForm X Z + H.bilinearForm k₁ k₃ = v)
        (h23 : W.bilinearForm Y Z + H.bilinearForm k₂ k₃ = w)
    {α β z : κ → ℤ} {α' β' z' : μ → ℤ} (haa : H.bilinearForm α α = M.bilinearForm α' α')
    (hab : H.bilinearForm α β = M.bilinearForm α' β')
        (hbb : H.bilinearForm β β = M.bilinearForm β' β')
        (hza : H.bilinearForm z α = M.bilinearForm z' α')
    (hzb : H.bilinearForm z β = M.bilinearForm z' β')
        (hzz : H.bilinearForm z z = M.bilinearForm z' z') (c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ : ℤ)
    (hk₁ : k₁ = c₁ • α + c₂ • β + c₃ • z) (hk₂ : k₂ = d₁ • α + d₂ • β + d₃ • z)
    (hk₃ : k₃ = e₁ • α + e₂ • β + e₃ • z) : (W.orthogonalSum M).Represents T := by
  subst hk₁ hk₂ hk₃
  have tr := bilinearForm_transport H M haa hab hbb hza hzb hzz
  refine represents_of_parts W M T hT X Y Z (c₁ • α' + c₂ • β' + c₃ • z')
    (d₁ • α' + d₂ • β' + d₃ • z') (e₁ • α' + e₂ • β' + e₃ • z') ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← tr]
    exact h11
  · rw [← tr]
    exact h22
  · rw [← tr]
    exact h33
  · rw [← tr]
    exact h12
  · rw [← tr]
    exact h13
  · rw [← tr]
    exact h23

/-- `P₄ ⊥ ⟨4⟩`, indexed by `Fin 4`. -/
def latticeP4_4 : GramLattice (Fin 4) := orthogonalSumFin latticeP4 (ofGram1 4 (by norm_num))

/-- `(I₃ ⊥ P₄) ⊥ ⟨4⟩ ≅ I₃ ⊥ (P₄ ⊥ ⟨4⟩)`. -/
theorem host4_isometric :
    (host4.orthogonalSum (ofGram1 4 (by norm_num))).Isometric
    ((standardLattice 3).orthogonalSum latticeP4_4) :=
  (((isometric_orthogonalSumFin (standardLattice 3) latticeP4).symm.orthogonalSum_left _).trans
    (isometric_orthogonalSum_assoc _ _ _)).trans
    (Isometric.orthogonalSum_right _ (isometric_orthogonalSumFin latticeP4
        (ofGram1 4 (by norm_num))))

/-- If every vector of norm at most 3 of `H` lies in a copy `ℤα + ℤβ` of `A₂`, a ternary lattice
`Γ(a, b, c; u, v, w)` with `a, b ≤ 3` and `c ≤ 4` represented by `I₃ ⊥ H` is represented by
`I₃ ⊥ P₄ ⊥ ⟨4⟩`. -/
theorem into_P4_4 {m : ℕ} (H : GramLattice (Fin m)) {α β : Fin m → ℤ} (haa : H.bilinearForm α α = 2)
    (hab : H.bilinearForm α β = -1) (hbb : H.bilinearForm β β = 2)
    (hno : ∀ z, H.quadraticForm z ≤ 3 → ∃ c₀ c₁ : ℤ, z = c₀ • α + c₁ • β) (T : GramLattice (Fin 3))
    {a b c u v w : ℤ} (hT : T.gram = !![a, u, v; u, b, w; v, w, c]) (ha : a ≤ 3) (hb : b ≤ 3)
    (hc : c ≤ 4) (hrep : ((standardLattice 3).orthogonalSum H).Represents T) :
    ((standardLattice 3).orthogonalSum latticeP4_4).Represents T := by
  obtain ⟨X, Y, Z, k₁, k₂, k₃, h11, h22, h33, h12, h13, h23⟩ := parts_of_represents hT hrep
  have hX0 : 0 ≤ (standardLattice 3).bilinearForm X X := (standardLattice 3).quadraticForm_nonneg X
  have hY0 : 0 ≤ (standardLattice 3).bilinearForm Y Y := (standardLattice 3).quadraticForm_nonneg Y
  have hZ0 : 0 ≤ (standardLattice 3).bilinearForm Z Z := (standardLattice 3).quadraticForm_nonneg Z
  obtain ⟨c₁, c₂, hk₁⟩ := hno k₁ (show H.bilinearForm k₁ k₁ ≤ 3 by linarith)
  obtain ⟨d₁, d₂, hk₂⟩ := hno k₂ (show H.bilinearForm k₂ k₂ ≤ 3 by linarith)
  by_cases hR : ∃ e₁ e₂ : ℤ, k₃ = e₁ • α + e₂ • β
  · -- the three components lie in the copy of `A₂`
    obtain ⟨e₁, e₂, hk₃⟩ := hR
    refine move_parts (standardLattice 3) H latticeP4_4 T hT h11 h22 h33 h12 h13 h23 (z := 0)
      (α' := ![1, 0, 0, 0]) (β' := ![0, -1, 0, 0]) (z' := 0) (haa.trans (by decide +kernel))
      (hab.trans (by decide +kernel)) (hbb.trans (by decide +kernel)) ?_ ?_ ?_ c₁ c₂ 0 d₁ d₂ 0
      e₁ e₂ 0 ?_ ?_ ?_
    · rw [bilinearForm_zero_left, bilinearForm_zero_left]
    · rw [bilinearForm_zero_left, bilinearForm_zero_left]
    · rw [bilinearForm_zero_left, bilinearForm_zero_left]
    · rw [hk₁, zero_smul, add_zero]
    · rw [hk₂, zero_smul, add_zero]
    · rw [hk₃, zero_smul, add_zero]
  · -- the third component is a vector of norm 4, shortest in its coset
    push Not at hR
    have h4 : H.bilinearForm k₃ k₃ = 4 := by
      have h3 : ¬ H.quadraticForm k₃ ≤ 3 := fun h => by
        obtain ⟨e₁, e₂, he⟩ := hno k₃ h
        exact hR e₁ e₂ he
      have h3' : 3 < H.bilinearForm k₃ k₃ := not_le.mp h3
      linarith
    have hmin : ∀ e₁ e₂ : ℤ, H.quadraticForm k₃ ≤ H.quadraticForm (k₃ - (e₁ • α + e₂ • β)) := by
      intro e₁ e₂
      by_contra hlt
      push Not at hlt
      have hq4 : H.quadraticForm k₃ = 4 := h4
      obtain ⟨f₁, f₂, hf⟩ := hno (k₃ - (e₁ • α + e₂ • β)) (by omega)
      refine hR (e₁ + f₁) (e₂ + f₂) ?_
      have e : k₃ = (k₃ - (e₁ • α + e₂ • β)) + (e₁ • α + e₂ • β) := by
        rw [sub_add_cancel]
      rw [e, hf]
      module
    obtain ⟨α', β', haa', hab', hbb', hzb, hza, s₁, s₂, t₁, t₂, hα, hβ⟩ :=
      a2_extend H haa hab hbb hmin
    have hk₁' : k₁ = (c₁ * s₁ + c₂ * t₁) • α' + (c₁ * s₂ + c₂ * t₂) • β' + (0 : ℤ) • k₃ := by
      rw [hk₁, hα, hβ]
      module
    have hk₂' : k₂ = (d₁ * s₁ + d₂ * t₁) • α' + (d₁ * s₂ + d₂ * t₂) • β' + (0 : ℤ) • k₃ := by
      rw [hk₂, hα, hβ]
      module
    have hk₃' : k₃ = (0 : ℤ) • α' + (0 : ℤ) • β' + (1 : ℤ) • k₃ := by module
    rcases hza with hza | hza
    · exact move_parts (standardLattice 3) H latticeP4_4 T hT h11 h22 h33 h12 h13 h23
        (α' := ![1, 0, 0, 0]) (β' := ![0, -1, 0, 0]) (z' := ![0, 0, 0, 1])
        (haa'.trans (by decide +kernel)) (hab'.trans (by decide +kernel))
        (hbb'.trans (by decide +kernel)) (hza.trans (by decide +kernel))
        (hzb.trans (by decide +kernel)) (h4.trans (by decide +kernel)) _ _ _ _ _ _ _ _ _ hk₁' hk₂'
        hk₃'
    · exact move_parts (standardLattice 3) H latticeP4_4 T hT h11 h22 h33 h12 h13 h23
        (α' := ![0, 1, 0, 0]) (β' := ![-1, 0, 0, 0]) (z' := ![0, 0, 1, 0])
        (haa'.trans (by decide +kernel)) (hab'.trans (by decide +kernel))
        (hbb'.trans (by decide +kernel)) (hza.trans (by decide +kernel))
        (hzb.trans (by decide +kernel)) (h4.trans (by decide +kernel)) _ _ _ _ _ _ _ _ _ hk₁' hk₂'
        hk₃'

/-- **The claim of §4.** If `I₃ ⊥ H` represents a test of row 4 and `H ⊇ A₂ = ℤα + ℤβ`, then `H`
has a vector of norm at most 3 outside `ℤα + ℤβ`. -/
theorem short_outside {m : ℕ} (H : GramLattice (Fin m)) {α β : Fin m → ℤ}
    (haa : H.bilinearForm α α = 2)
    (hab : H.bilinearForm α β = -1) (hbb : H.bilinearForm β β = 2)
    (h4 : ∃ T ∈ testRow3_4, ((standardLattice 3).orthogonalSum H).Represents T) :
    ∃ z, H.quadraticForm z ≤ 3 ∧ ∀ c₀ c₁ : ℤ, z ≠ c₀ • α + c₁ • β := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hT, hrep⟩ := h4
  have key : ∀ {a b c u v w : ℤ}, T.gram = !![a, u, v; u, b, w; v, w, c] → a ≤ 3 → b ≤ 3 →
      c ≤ 4 → False := fun hG ha hb hc =>
    exclusion4 T hT 1 (ofGram1 4 (by norm_num)) (minimumGe_ofGram1 _ le_rfl)
      (host4_isometric.represents.trans (into_P4_4 H haa hab hbb hno T hG ha hb hc hrep))
  simp only [testRow3_4, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact key (ofGram3_gram ..) (by norm_num) (by norm_num) (by norm_num)
  · exact key (ofGram3_gram ..) (by norm_num) (by norm_num) (by norm_num)
  · exact key (ofGram3_gram ..) (by norm_num) (by norm_num) (by norm_num)
  · exact key (ofGram3_gram ..) (by norm_num) (by norm_num) (by norm_num)

theorem gram_A2_2 : (orthogonalSumFin rootA2 (ofGram1 2 (by norm_num))).gram =
    !![2, -1, 0; -1, 2, 0; 0, 0, 2] := by decide +kernel

theorem gram_A2_3 : (orthogonalSumFin rootA2 (ofGram1 3 (by norm_num))).gram =
    !![2, -1, 0; -1, 2, 0; 0, 0, 3] := by decide +kernel

theorem gram_bracket21212 : bracket21212.gram = !![2, 1, 0; 1, 2, 1; 0, 1, 2] := rfl

theorem gram_bracket21213 : bracket21213.gram = !![2, 1, 0; 1, 2, 1; 0, 1, 3] := rfl

/-- **Three unit directions.** Row 2 gives `H ⊇ A₂`, row 4 a vector of norm at most 3 outside it;
a shortest vector of its coset and `A₂` span `A₂ ⊥ ⟨d⟩` or `P_d` with `d ∈ {2, 3}`. -/
theorem sufficiency_3 {m : ℕ} (H : GramLattice (Fin m)) (hH : NoUnit H)
    (h2 : ((standardLattice 3).orthogonalSum H).Represents testI1A2)
    (h4 : ∃ T ∈ testRow3_4, ((standardLattice 3).orthogonalSum H).Represents T) :
    ∃ M ∈ Classification.list3, ((standardLattice 3).orthogonalSum H).Represents M := by
  classical
  -- a copy of `A₂` in `H`
  have hA : H.Represents rootA2 := by
    have h1 : ((standardLattice 3).orthogonalSum H).Represents
        ((standardLattice 1).orthogonalSum rootA2) :=
      h2.trans (testI1A2_isometric.trans
          (isometric_orthogonalSumFin (standardLattice 1) rootA2).symm).represents
    obtain ⟨k', hk', h3⟩ := represents_complement_one H hH rootA2 h1
    obtain rfl : k' = 2 := by omega
    exact (step_A2 H h3).resolve_left fun ⟨y, hy⟩ => hH y hy
  rw [represents_iff_vectors] at hA
  obtain ⟨x, hx⟩ := hA
  have haa : H.bilinearForm (x 0) (x 0) = 2 := by rw [hx, rootA2_gram]; rfl
  have hab : H.bilinearForm (x 0) (x 1) = -1 := by rw [hx, rootA2_gram]; rfl
  have hbb : H.bilinearForm (x 1) (x 1) = 2 := by rw [hx, rootA2_gram]; rfl
  -- a short vector outside it, and a shortest vector `z` of its coset
  obtain ⟨z₀, hz₀, hz₀R⟩ := short_outside H haa hab hbb h4
  have hS : ∃ n : ℕ, ∃ c₀ c₁ : ℤ, H.quadraticForm (z₀ - (c₀ • x 0 + c₁ • x 1)) = n :=
    ⟨(H.quadraticForm z₀).toNat, 0, 0, by
      rw [zero_smul, zero_smul, add_zero, sub_zero]
      exact (Int.toNat_of_nonneg (H.quadraticForm_nonneg z₀)).symm⟩
  obtain ⟨c₀, c₁, hz⟩ := Nat.find_spec hS
  have hle : ∀ d₀ d₁ : ℤ, (Nat.find hS : ℤ) ≤ H.quadraticForm (z₀ - (d₀ • x 0 + d₁ • x 1)) := by
    intro d₀ d₁
    have h0 := H.quadraticForm_nonneg (z₀ - (d₀ • x 0 + d₁ • x 1))
    have := Nat.find_min' hS ⟨d₀, d₁, (Int.toNat_of_nonneg h0).symm⟩
    omega
  generalize hzdef : z₀ - (c₀ • x 0 + c₁ • x 1) = z at hz
  have hmin : ∀ d₀ d₁ : ℤ, H.quadraticForm z ≤ H.quadraticForm (z - (d₀ • x 0 + d₁ • x 1)) := by
    intro d₀ d₁
    have e : z - (d₀ • x 0 + d₁ • x 1) = z₀ - ((c₀ + d₀) • x 0 + (c₁ + d₁) • x 1) := by
      rw [← hzdef]
      module
    rw [e, hz]
    exact hle _ _
  have hz3 : H.quadraticForm z ≤ 3 := by
    have := hle 0 0
    rw [zero_smul, zero_smul, add_zero, sub_zero] at this
    rw [hz]
    linarith
  have hzR : ∀ d₀ d₁ : ℤ, z ≠ d₀ • x 0 + d₁ • x 1 := by
    intro d₀ d₁ h
    refine hz₀R (c₀ + d₀) (c₁ + d₁) ?_
    have e : z₀ = z + (c₀ • x 0 + c₁ • x 1) := by
      rw [← hzdef, sub_add_cancel]
    rw [e, h]
    module
  have hz0 : z ≠ 0 := fun h => hzR 0 0 (by rw [h, zero_smul, zero_smul, add_zero])
  have hd : H.quadraticForm z = 2 ∨ H.quadraticForm z = 3 := by
    have := H.quadraticForm_pos hz0
    have := hH z
    omega
  obtain ⟨α', β', haa', hab', hbb', hzb, hza, -⟩ := a2_extend H haa hab hbb hmin
  have hαz : H.bilinearForm α' z = H.bilinearForm z α' := H.bilinearForm_comm _ _
  have hβz : H.bilinearForm β' z = 0 := by rw [H.bilinearForm_comm]; exact hzb
  rcases hza with hza | hza
  · -- `A₂ ⊥ ⟨d⟩`
    rcases hd with hd | hd
    · exact list3_of_host H _ (represents_rank3 H _ gram_A2_2 α' β' z haa' hbb' hd hab'
        (hαz.trans hza) hβz) list3_I3_A2_2
    · exact list3_of_host H _ (represents_rank3 H _ gram_A2_3 α' β' z haa' hbb' hd hab'
        (hαz.trans hza) hβz) list3_I3_A2_3
  · -- `P_d`, with basis `-β', α', z`
    have h1 : H.bilinearForm (-β') (-β') = 2 := by
      rw [bilinearForm_neg_left, bilinearForm_neg_right, hbb']; norm_num
    have h2 : H.bilinearForm (-β') α' = 1 := by
      rw [bilinearForm_neg_left, H.bilinearForm_comm, hab']; norm_num
    have h3 : H.bilinearForm (-β') z = 0 := by rw [bilinearForm_neg_left, hβz]; norm_num
    rcases hd with hd | hd
    · exact list3_of_host H _ (represents_rank3 H _ gram_bracket21212 (-β') α' z h1 haa' hd h2 h3
        (hαz.trans hza)) list3_I3_P2
    · exact list3_of_host H _ (represents_rank3 H _ gram_bracket21213 (-β') α' z h1 haa' hd h2 h3
        (hαz.trans hza)) list3_I3_P3

/-! ### Sufficiency -/

/-- **A lattice representing a member of every row of Table 1 contains a 3-universal lattice of
rank 6** (§4). -/
theorem represents_list3_of_rows {r : ℕ} (L : GramLattice (Fin r))
    (h : ∀ i : Fin 6, ∃ T ∈ testRowList3 i, L.Represents T) : ∃ M ∈ Classification.list3,
    L.Represents M := by
  obtain ⟨k, m, H, hkm, hH, hiso⟩ := exists_units_split r L
  have hrow : ∀ i : Fin 6, ∃ T ∈ testRowList3 i,
      ((standardLattice k).orthogonalSum H).Represents T := fun i => by
    obtain ⟨T, hT, hrep⟩ := h i
    exact ⟨T, hT, hiso.symm.represents.trans hrep⟩
  suffices hs : ∃ M ∈ Classification.list3, ((standardLattice k).orthogonalSum H).Represents M by
    obtain ⟨M, hM, hrep⟩ := hs
    exact ⟨M, hM, hiso.represents.trans hrep⟩
  -- the unit lifts of rows 1, 2, 3, the only members of their rows
  have single : ∀ (i : Fin 6) (T₀ : GramLattice (Fin 3)), testRowList3 i = [T₀] →
      ((standardLattice k).orthogonalSum H).Represents T₀ := fun i T₀ hi => by
    obtain ⟨T, hT, hrep⟩ := hrow i
    rw [hi, List.mem_singleton] at hT
    exact hT ▸ hrep
  have h1 := single 0 testI3 rfl
  have h2 := single 1 testI1A2 rfl
  have h3 := single 2 test133 rfl
  have hk3 : 3 ≤ k := three_le_of_represents_I3 H hH h1
  by_cases hk6 : 6 ≤ k
  · obtain ⟨M, hM, hrep⟩ := list3_I6
    exact ⟨M, hM, (Represents.of_left H (standard_represents_standard hk6)).trans hrep⟩
  · have hk : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk with rfl | rfl | rfl
    · exact sufficiency_3 H hH h2 (hrow 3)
    · exact sufficiency_4 H hH h3 (hrow 4)
    · exact sufficiency_5 H hH (hrow 5)

/-- **Sufficiency.** If the eleven lattices of `Classification.list3` are 3-universal, a lattice
representing a member of every row of Table 1 is 3-universal. -/
theorem universal_of_rows (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3) {r : ℕ}
    (L : GramLattice (Fin r))
    (h : ∀ i : Fin 6, ∃ T ∈ testRowList3 i, L.Represents T) : L.IsUniversal 3 := by
  obtain ⟨M, hM, hrep⟩ := represents_list3_of_rows L h
  exact fun s hs S => hrep.trans (hU M hM hs S)

end UniversalityCriteria

end KimKimOh
