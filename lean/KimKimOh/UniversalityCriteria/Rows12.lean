import KimKimOh.UniversalityCriteria.CommonExceptions

/-!
# Lemma 3.1: the families of rows 1 and 2

* Row 1 (`I₃`): the family `I₂ ⊥ H` with `H` unit-free. Every ternary lattice other than `I₃` is
  `I_k ⊥ V` with `k ≤ 2` and `V` unit-free (`cover1`), and `I₃` is not represented (`exclusion1`).
* Row 2 (`⟨1⟩ ⊥ A₂`): the family `I₃ ⊥ H` with `H` unit-free and without a copy of `A₂`
  (`Row2Compl`). These complements are closed under orthogonal sums (`represents_A2_orthogonalSum`);
  `⟨1⟩ ⊥ A₂` is not represented (`exclusion2`, by `step_A2`); and every other ternary lattice is
  (`cover2`): if it contains `A₂`, it is `I₃`, `A₂ ⊥ ⟨q⟩` or `[2,1,2,1,γ]` (`struct_A2`).

In both covers the complement has rank at most 3. `UniversalityCriteria/Universal.lean` turns the
covers of the six rows into one lattice per row whose exceptions are exactly the row.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

set_option maxRecDepth 10000

/-! ### Identifications -/

theorem testI3_isometric : testI3.Isometric (standardLattice 3) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

/-- `⟨1⟩ ⊥ A₂ ≅ I₁ ⊥ A₂`, with the Gram matrix `[[2, -1], [-1, 2]]` of `rootA2`. -/
theorem testI1A2_isometric : testI1A2.Isometric (orthogonalSumFin (standardLattice 1) rootA2) :=
  isometric_of_matrices _ _ (diagonal ![1, 1, -1]) (diagonal ![1, 1, -1]) (by decide +kernel)
    (by decide +kernel)

/-- A lattice does not represent a lattice of larger rank. -/
theorem not_represents_of_rank_lt {m s : ℕ} (N : GramLattice (Fin m)) (S : GramLattice (Fin s))
    (h : m < s) : ¬ N.Represents S := by
  rintro ⟨X, hX⟩
  have := card_le_of_injective X (N.injective_of_gram S hX)
  simp only [Fintype.card_fin] at this
  omega

/-! ### Row 1 -/

/-- `I₂ ⊥ H` with `H` unit-free does not represent `I₃`. -/
theorem exclusion1 {m : ℕ} (H : GramLattice (Fin m)) (hH : NoUnit H) :
    ¬ ((standardLattice 2).orthogonalSum H).Represents testI3 := by
  intro h
  have h1 : ((standardLattice 2).orthogonalSum H).Represents
      ((standardLattice 3).orthogonalSum (standardLattice 0)) :=
    h.trans (testI3_isometric.trans
      (isometric_orthogonalSum_rank_zero (standardLattice 3) (standardLattice 0)).symm).represents
  have := (represents_complement 3 H hH (standardLattice 0) h1).1
  omega

/-- Every ternary lattice is `I₃` or is represented by `I₂ ⊥ H` for some unit-free `H`. -/
theorem cover1 (T : GramLattice (Fin 3)) : (∃ M ∈ testRow3_1, T.Isometric M) ∨
    ∃ (m : ℕ) (H : GramLattice (Fin m)), m ≤ 3 ∧ NoUnit H ∧
      ((standardLattice 2).orthogonalSum H).Represents T := by
  obtain ⟨k, m, V, hkm, hV, hiso⟩ := exists_units_split 3 T
  by_cases hk : k = 3
  · left
    subst hk
    obtain rfl : m = 0 := by omega
    exact ⟨testI3, by simp [testRow3_1],
      hiso.trans ((isometric_orthogonalSum_rank_zero (standardLattice 3) V).trans
      testI3_isometric.symm)⟩
  · right
    exact ⟨m, V, by omega, hV, (Represents.orthogonalSum_left
      (standard_represents_standard (by omega)) V).trans
      hiso.symm.represents⟩

/-! ### Row 2 -/

/-- The complements of row 2: unit-free, without a copy of `A₂`. -/
def Row2Compl (m : ℕ) (H : GramLattice (Fin m)) : Prop :=
  NoUnit H ∧ ¬ H.Represents rootA2

/-- In an orthogonal sum of unit-free lattices, a copy of `A₂` lies in one summand: a root lies in
one summand, and two roots with pairing `-1` lie in the same one. -/
theorem represents_A2_orthogonalSum {ι κ : Type*} [Fintype ι] [Fintype κ] {H : GramLattice ι}
    {H' : GramLattice κ} (h : NoUnit H) (h' : NoUnit H')
    (hrep : (H.orthogonalSum H').Represents rootA2) : H.Represents rootA2 ∨
        H'.Represents rootA2 := by
  rw [represents_orthogonalSum_iff] at hrep
  obtain ⟨x, y, hxy⟩ := hrep
  have hA : ∀ i j, rootA2.gram i j = ![![2, -1], ![-1, 2]] i j := fun i j => rfl
  have hn : ∀ i, H.quadraticForm (x i) + H'.quadraticForm (y i) = 2 := fun i => by
    have := norms_of_orthogonalSum hxy i
    rw [this, hA]
    fin_cases i <;> rfl
  have hcase : ∀ i, y i = 0 ∨ x i = 0 := fun i => by
    have h1 := H.quadraticForm_nonneg (x i)
    have h2 := H'.quadraticForm_nonneg (y i)
    have h3 := h (x i)
    have h4 := h' (y i)
    have h5 := hn i
    have : H.quadraticForm (x i) = 0 ∨ H'.quadraticForm (y i) = 0 := by omega
    rcases this with h0 | h0
    · exact Or.inr ((H.quadraticForm_eq_zero_iff).mp h0)
    · exact Or.inl ((H'.quadraticForm_eq_zero_iff).mp h0)
  have hoff : H.bilinearForm (x 0) (x 1) + H'.bilinearForm (y 0) (y 1) = -1 := by
    rw [hxy, hA]
    rfl
  rcases hcase 0 with hy0 | hx0 <;> rcases hcase 1 with hy1 | hx1
  · left
    rw [represents_iff_vectors]
    refine ⟨x, fun i j => ?_⟩
    have := hxy i j
    have hyi : y i = 0 := by
      fin_cases i
      · exact hy0
      · exact hy1
    rw [hyi, bilinearForm_zero_left, add_zero] at this
    exact this
  · exfalso
    rw [hy0, hx1, bilinearForm_zero_left, bilinearForm_zero_right] at hoff
    norm_num at hoff
  · exfalso
    rw [hx0, hy1, bilinearForm_zero_left, bilinearForm_zero_right] at hoff
    norm_num at hoff
  · right
    rw [represents_iff_vectors]
    refine ⟨y, fun i j => ?_⟩
    have := hxy i j
    have hxi : x i = 0 := by
      fin_cases i
      · exact hx0
      · exact hx1
    rw [hxi, bilinearForm_zero_left, zero_add] at this
    exact this

/-- `I₃ ⊥ H` does not represent `⟨1⟩ ⊥ A₂` if `H` is unit-free without a copy of `A₂`: the
complement `I₂ ⊥ H` of a unit would contain `A₂` (`step_A2`). -/
theorem exclusion2 {m : ℕ} (H : GramLattice (Fin m)) (hH : Row2Compl m H) :
    ¬ ((standardLattice 3).orthogonalSum H).Represents testI1A2 := by
  intro h
  have h1 : ((standardLattice 3).orthogonalSum H).Represents
      ((standardLattice 1).orthogonalSum rootA2) :=
    h.trans (testI1A2_isometric.trans (isometric_orthogonalSumFin (standardLattice 1)
        rootA2).symm).represents
  obtain ⟨k', hk', h2⟩ := represents_complement_one H hH.1 rootA2 h1
  obtain rfl : k' = 2 := by omega
  rcases step_A2 H h2 with ⟨y, hy⟩ | h3
  · exact hH.1 y hy
  · exact hH.2 h3

/-- `I₃ ⊇ A₂`, by `e₁ - e₂` and `e₂ - e₃`. -/
theorem I3_represents_A2 : (standardLattice 3).Represents rootA2 :=
  ⟨!![1, 0; -1, 1; 0, -1], by decide +kernel⟩

/-- Every ternary lattice is `⟨1⟩ ⊥ A₂` or is represented by `I₃ ⊥ H` for some unit-free `H`
without a copy of `A₂`. -/
theorem cover2 (T : GramLattice (Fin 3)) : (∃ M ∈ testRow3_2, T.Isometric M) ∨
    ∃ (m : ℕ) (H : GramLattice (Fin m)), m ≤ 3 ∧ Row2Compl m H ∧
      ((standardLattice 3).orthogonalSum H).Represents T := by
  obtain ⟨k, m, V, hkm, hV, hiso⟩ := exists_units_split 3 T
  by_cases hA : V.Represents rootA2
  swap
  · right
    exact ⟨m, V, by omega, ⟨hV, hA⟩,
      (Represents.orthogonalSum_left (standard_represents_standard (by omega)) V).trans
      hiso.symm.represents⟩
  rcases struct_A2 V hV hA with ⟨hm, hVA⟩ | ⟨hm, hcase⟩ | hm
  · -- `T ≅ I₁ ⊥ A₂`
    left
    obtain rfl : k = 1 := by omega
    subst hm
    exact ⟨testI1A2, by simp [testRow3_2], hiso.trans ((Isometric.orthogonalSum_right _ hVA).trans
      ((isometric_orthogonalSumFin (standardLattice 1) rootA2).trans testI1A2_isometric.symm))⟩
  · -- `T` has no unit and contains `A₂`
    right
    obtain rfl : k = 0 := by omega
    subst hm
    have hVT : V.Represents T := (isometric_standard_zero V).represents.trans hiso.symm.represents
    rcases hcase with ⟨N, hq, hVN⟩ | ⟨P, γ, hγ, hP, hVP⟩
    · -- `A₂ ⊥ ⟨q⟩` lies in `I₃ ⊥ ⟨q⟩`
      exact ⟨1, N, by norm_num, ⟨noUnit_rank_one N hq,
        not_represents_of_rank_lt N rootA2 (by norm_num)⟩,
        ((Represents.orthogonalSum_left I3_represents_A2 N).trans hVN.symm.represents).trans hVT⟩
    · by_cases hγ2 : γ = 2
      · -- `[2,1,2,1,2] = A₃` lies in `I₃`
        subst hγ2
        have hrepP : (standardLattice 3).Represents P :=
          represents_rank3 (standardLattice 3) P hP ![1, 1, 0] ![0, 1, 1] ![-1, 1, 0]
            (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)
        exact ⟨0, standardLattice 0, by norm_num,
          ⟨noUnit_rank_zero _, not_represents_of_rank_lt (standardLattice 0) rootA2 (by norm_num)⟩,
          (Represents.of_left _ hrepP).trans (hVP.symm.represents.trans hVT)⟩
      · -- `[2,1,2,1,γ]` lies in `I₃ ⊥ ⟨γ - 1⟩`
        have hγ3 : 0 < γ - 1 := by omega
        have hrepP : ((standardLattice 3).orthogonalSum (ofGram1 (γ - 1) hγ3)).Represents P := by
          refine represents_of_parts (standardLattice 3) _ P hP ![1, 1, 0] ![0, 1, 1] ![0, 0, 1] 0 0
            (fun _ => 1) ?_ ?_ ?_ ?_ ?_ ?_
          all_goals simp [standard_bilinearForm, Fin.sum_univ_three, ofGram1_bilinearForm,
              bilinearForm_zero_left]
        exact ⟨1, ofGram1 (γ - 1) hγ3, by norm_num,
          ⟨(minimumGe_ofGram1 hγ3 (by omega : (2 : ℤ) ≤ γ - 1)).noUnit le_rfl,
            not_represents_of_rank_lt _ rootA2 (by norm_num)⟩,
          hrepP.trans (hVP.symm.represents.trans hVT)⟩
  · omega

end UniversalityCriteria

end KimKimOh
