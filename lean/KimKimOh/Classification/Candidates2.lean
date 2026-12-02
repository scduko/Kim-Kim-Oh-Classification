import KimKimOh.Classification.Candidates2.Step23
import KimKimOh.Classification.Statement

/-!
# The 2-universal lattices of rank at most 5 are on the list (KKO §3)

`Classification.candidates_2`: a 2-universal lattice has rank at least 5, and if its rank is 5 it
is isometric to one of the eleven lattices of `Classification.list2` (with the identifications
`Classification.id_*`; the isometry and representation lemmas here are general).

Write `L ≅ I₂ ⊥ L₀` (`⟨1, 1⟩` splits off). By `step_A2`, `L₀` has a vector of norm 1 or
contains `A₂`.
* Norm 1: `L ≅ I₃ ⊥ L₁`, and `L₁` has a vector of norm 1 or 2 (`step_213`). With norm 1,
  `L ≅ I₄ ⊥ L₂` with a vector of norm 1, 2 or 3 in `L₂` (`step_214`). Otherwise `L₁` has minimum
  2, and `⟨3, 3⟩` forces `L₁ ≅ [2, b, c]` with `b ∈ {0, 1}`, `c ∈ {2, 3}` (`not_represents_33`).
* No norm 1: `L₀ ≅ A₂ ⊥ ⟨q⟩` or `[2, 1, 2, 1, γ]` (`struct_A2`), and `⟨2, 3⟩` forces
  `q, γ ∈ {2, 3}` (`not_represents_23_A2N`, `not_represents_23_P`).
-/

namespace KimKimOh

open Matrix GramLattice

theorem isometric_of_gram_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (N C : GramLattice ι)
    (h : N.gram = C.gram) : N.Isometric C :=
  ⟨1, by simp [h], 1, by simp⟩

theorem isometric_of_matrices {n : ℕ} (L M : GramLattice (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℤ) (h1 : Xᵀ * L.gram * X = M.gram) (h2 : X * Y = 1) :
    L.Isometric M :=
  ⟨X, h1, Y, h2⟩

/-- `Iₖ ⊥ (I₁ ⊥ N) ≅ I_{k+1} ⊥ N`. -/
theorem isometric_standard_succ {κ : Type*} [Fintype κ] [DecidableEq κ] (k : ℕ)
    (N : GramLattice κ) :
    ((standardLattice k).orthogonalSum ((standardLattice 1).orthogonalSum N)).Isometric
      ((standardLattice (k + 1)).orthogonalSum N) :=
  (isometric_orthogonalSum_assoc _ _ _).symm.trans
      ((isometric_standard_add k 1).orthogonalSum_left N)

/-- `[2, 1, 2]`. -/
def latticeA2p : GramLattice (Fin 2) :=
  ofLDL !![2, 1; 1, 2] !![1, 1 / 2; 0, 1] !![1, -1 / 2; 0, 1] ![2, 3 / 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The concrete identifications -/

namespace Classification

set_option maxRecDepth 10000

theorem id_I4_1 : (orthogonalSumFin (standardLattice 4) (diagonalLatticeFin ![1])).Isometric
    (standardLattice 5) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id_I4_2 : (orthogonalSumFin (standardLattice 4) (diagonalLatticeFin ![2])).Isometric
    (diagonalLatticeFin ![1, 1, 1, 1, 2]) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id_I4_3 : (orthogonalSumFin (standardLattice 4) (diagonalLatticeFin ![3])).Isometric
    (diagonalLatticeFin ![1, 1, 1, 1, 3]) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id_I3_22 : (orthogonalSumFin (standardLattice 3) (diagonalLatticeFin ![2, 2])).Isometric
    (diagonalLatticeFin ![1, 1, 1, 2, 2]) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id_I3_23 : (orthogonalSumFin (standardLattice 3) (diagonalLatticeFin ![2, 3])).Isometric
    (diagonalLatticeFin ![1, 1, 1, 2, 3]) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)
theorem id_I3_A2 : (orthogonalSumFin (standardLattice 3) latticeA2p).Isometric
    (orthogonalSumFin (standardLattice 3) rootA2) :=
  isometric_of_matrices _ _ (diagonal ![1, 1, 1, 1, -1]) (diagonal ![1, 1, 1, 1, -1])
    (by decide +kernel) (by decide +kernel)
theorem id_I2_A2_2 :
    (orthogonalSumFin (standardLattice 2)
    (orthogonalSumFin rootA2 (diagonalLatticeFin ![2]))).Isometric
    (orthogonalSumFin (diagonalLatticeFin ![1, 1, 2]) rootA2) :=
  isometric_of_matrices _ _ !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1;
    0, 0, 1, 0, 0] !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0]
    (by decide +kernel) (by decide +kernel)
theorem id_I2_A2_3 :
    (orthogonalSumFin (standardLattice 2)
    (orthogonalSumFin rootA2 (diagonalLatticeFin ![3]))).Isometric
    (orthogonalSumFin (diagonalLatticeFin ![1, 1, 3]) rootA2) :=
  isometric_of_matrices _ _ !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1;
    0, 0, 1, 0, 0] !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0]
    (by decide +kernel) (by decide +kernel)

end Classification

end KimKimOh

namespace KimKimOh

open Matrix GramLattice

theorem rank_one_quadraticForm (K : GramLattice (Fin 1)) (y : Fin 1 → ℤ) :
    K.quadraticForm y = K.gram 0 0 * y 0 ^ 2 := by
  simp [quadraticForm, bilinearForm, dotProduct, mulVec]
  ring

theorem rank_one_pos (K : GramLattice (Fin 1)) : 0 < K.gram 0 0 := by
  have := K.quadraticForm_pos (v := fun _ => 1) (fun h => by simpa using congrFun h 0)
  rw [rank_one_quadraticForm] at this
  simpa using this

theorem isometric_orthogonalSumFin_orthogonalSumFin {a b c : ℕ} (A : GramLattice (Fin a))
    (B : GramLattice (Fin b))
    (C : GramLattice (Fin c)) : (A.orthogonalSum (B.orthogonalSum C)).Isometric
    (orthogonalSumFin A (orthogonalSumFin B C)) :=
  (Isometric.orthogonalSum_right A (isometric_orthogonalSumFin B C)).trans
      (isometric_orthogonalSumFin A (orthogonalSumFin B C))

theorem gram_eq_diagonal1 (K : GramLattice (Fin 1)) {c : ℤ} (hc : 0 < c) (h : K.gram 0 0 = c) :
    K.Isometric (diagonalLatticeFin ![c] (fun i => by fin_cases i; exact hc)) :=
  isometric_of_gram_eq _ _
      (by ext i j; fin_cases i; fin_cases j; simp [h, diagonalLatticeFin, diagonalLattice])

theorem not_zero_of_fin0 {x : Fin 0 → ℤ} : x = 0 := funext fun i => i.elim0

namespace Classification

/-- **The candidates for `n = 2`** (KKO §3). -/
theorem candidates_2 {r : ℕ} (L : GramLattice (Fin r)) (hL : L.IsUniversal 2) :
    5 ≤ r ∧ (r = 5 → ∃ M ∈ list2, L.Isometric M) := by
  have hdetI2 : (standardLattice 2).gram.det = 1 := by simp [standardLattice, diagonalLattice]
  obtain ⟨m₀, L₀, hc₀, hiso₀⟩ := L.exists_split (standardLattice 2) hdetI2 (hL (le_refl 2) _)
  simp only [Fintype.card_fin] at hc₀
  have U₀ := hiso₀.isUniversal_iff.mp hL
  by_cases hn1 : ∃ y, L₀.quadraticForm y = 1
  · -- a vector of norm 1 in `L₀`
    obtain ⟨y, hy⟩ := hn1
    obtain ⟨m₁, L₁, hc₁, hiso₁⟩ := split_unit L₀ hy
    simp only [Fintype.card_fin] at hc₁
    have iso₁ : L.Isometric ((standardLattice 3).orthogonalSum L₁) :=
      hiso₀.trans ((Isometric.orthogonalSum_right _ hiso₁).trans (isometric_standard_succ 2 L₁))
    have U₁ := iso₁.isUniversal_iff.mp hL
    obtain ⟨y₁, hy₁⟩ := step_213 L₁ (U₁ (le_refl 2) _)
    by_cases hn1' : ∃ y, L₁.quadraticForm y = 1
    · -- `L ≅ I₄ ⊥ L₂`
      obtain ⟨z, hz⟩ := hn1'
      obtain ⟨m₂, L₂, hc₂, hiso₂⟩ := split_unit L₁ hz
      simp only [Fintype.card_fin] at hc₂
      have iso₂ : L.Isometric ((standardLattice 4).orthogonalSum L₂) :=
        iso₁.trans ((Isometric.orthogonalSum_right _ hiso₂).trans (isometric_standard_succ 3 L₂))
      have U₂ := iso₂.isUniversal_iff.mp hL
      obtain ⟨w, hw⟩ := step_214 L₂ (U₂ (le_refl 2) _)
      have hw0 : w ≠ 0 := by
        rintro rfl
        simp [quadraticForm, bilinearForm] at hw
      have hm₂ : m₂ ≠ 0 := by
        rintro rfl
        exact hw0 not_zero_of_fin0
      refine ⟨by omega, fun hr => ?_⟩
      obtain rfl : m₂ = 1 := by omega
      have hcpos := rank_one_pos L₂
      have hw' : w 0 ≠ 0 := fun h => hw0 (funext fun i => by fin_cases i; exact h)
      have hw1 : 1 ≤ w 0 ^ 2 := by
        have := pow_ne_zero 2 hw'
        have := sq_nonneg (w 0)
        omega
      rw [rank_one_quadraticForm] at hw
      have hc3 : L₂.gram 0 0 ≤ 3 := by rcases hw with h | h | h <;> nlinarith
      have hc : L₂.gram 0 0 = 1 ∨ L₂.gram 0 0 = 2 ∨ L₂.gram 0 0 = 3 := by omega
      have chain : ∀ c (hc : 0 < c), L₂.gram 0 0 = c →
          L.Isometric (orthogonalSumFin (standardLattice 4)
          (diagonalLatticeFin ![c] (fun i => by fin_cases i; exact hc))) :=
        fun c hc h => iso₂.trans (((Isometric.orthogonalSum_right _
          (gram_eq_diagonal1 L₂ hc h)).trans
          (isometric_orthogonalSumFin _ _)))
      rcases hc with h | h | h
      · exact ⟨_, by simp [list2], (chain 1 one_pos h).trans id_I4_1⟩
      · exact ⟨_, by simp [list2], (chain 2 two_pos h).trans id_I4_2⟩
      · exact ⟨_, by simp [list2], (chain 3 (by norm_num) h).trans id_I4_3⟩
    · -- `L₁` has minimum 2
      push Not at hn1'
      have hy₁2 : L₁.quadraticForm y₁ = 2 := hy₁.resolve_left (hn1' y₁)
      have hy₁0 : y₁ ≠ 0 := by
        rintro rfl
        simp [quadraticForm, bilinearForm] at hy₁2
      have hm₁ : m₁ ≠ 0 := by
        rintro rfl
        exact hy₁0 not_zero_of_fin0
      have hmin : ∀ w, w ≠ 0 → 2 ≤ L₁.quadraticForm w := fun w hw => by
        have := L₁.quadraticForm_pos hw
        have := hn1' w
        omega
      have hm₁' : m₁ ≠ 1 := by
        rintro rfl
        -- `L₁ = ⟨2⟩`
        have h2 : L₁.gram 0 0 = 2 := by
          have h1 := hn1' (fun _ => 1)
          rw [rank_one_quadraticForm] at h1
          have hp := rank_one_pos L₁
          have hy := hy₁2
          rw [rank_one_quadraticForm] at hy
          have : y₁ 0 ≠ 0 := fun h => hy₁0 (funext fun i => by fin_cases i; exact h)
          have : 1 ≤ y₁ 0 ^ 2 := by
            have := pow_ne_zero 2 this
            have := sq_nonneg (y₁ 0)
            omega
          simp at h1
          have : L₁.gram 0 0 ≤ 2 := by nlinarith
          omega
        have hu : L₁.quadraticForm (fun _ => 1) = 2 := by rw [rank_one_quadraticForm]; simp [h2]
        exact not_represents_33 L₁ _ hu (short_of_rank_one L₁ h2) (U₁ (le_refl 2) _)
      refine ⟨by omega, fun hr => ?_⟩
      obtain rfl : m₁ = 2 := by omega
      obtain ⟨b, c, N, hb0, hb1, hc2, hN, hiso⟩ := exists_reduced_rank2 L₁ y₁ hy₁0 hy₁2 hmin
      have isoN : L.Isometric ((standardLattice 3).orthogonalSum N) :=
        iso₁.trans (Isometric.orthogonalSum_right _ hiso)
      have UN := isoN.isUniversal_iff.mp hL
      have hc3 : c ≤ 3 := by
        by_contra h
        push Not at h
        exact not_represents_33 N ![1, 0]
          (by simp [quadraticForm, bilinearForm, hN, mulVec, dotProduct])
          (short_of_reduced N ⟨by omega, by omega⟩ (by omega) hN) (UN (le_refl 2) _)
      have hb : b = 0 ∨ b = 1 := by omega
      have hc : c = 2 ∨ c = 3 := by omega
      have chain : ∀ C : GramLattice (Fin 2), N.gram = C.gram →
          L.Isometric (orthogonalSumFin (standardLattice 3) C) := fun C h =>
        isoN.trans ((Isometric.orthogonalSum_right _ (isometric_of_gram_eq N C h)).trans
          (isometric_orthogonalSumFin _ _))
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · refine ⟨_, by simp [list2], (chain (diagonalLatticeFin ![2, 2]) ?_).trans id_I3_22⟩
        rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> rfl
      · refine ⟨_, by simp [list2], (chain (diagonalLatticeFin ![2, 3]) ?_).trans id_I3_23⟩
        rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> rfl
      · refine ⟨_, by simp [list2], (chain latticeA2p ?_).trans id_I3_A2⟩
        rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> rfl
      · refine ⟨_, by simp [list2], chain bracket213 ?_⟩
        rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · -- no vector of norm 1 in `L₀`: `L₀ ⊇ A₂`
    push Not at hn1
    have hA : L₀.Represents rootA2 := (step_A2 L₀ (U₀ (le_refl 2) _)).resolve_left
      (fun ⟨y, hy⟩ => hn1 y hy)
    rcases struct_A2 L₀ hn1 hA with ⟨hm, hiso⟩ | ⟨hm, hcase⟩ | hm
    · exfalso
      exact not_represents_23_A2 ((Isometric.orthogonalSum_right _ hiso).isUniversal_iff.mp U₀
          (le_refl 2) _)
    · refine ⟨by omega, fun _ => ?_⟩
      subst hm
      rcases hcase with ⟨N, hq, hiso⟩ | ⟨P, γ, hγ, hP, hiso⟩
      · have iso' := hiso₀.trans (Isometric.orthogonalSum_right _ hiso)
        have hq3 : N.gram 0 0 ≤ 3 := by
          by_contra h
          push Not at h
          exact not_represents_23_A2N N h (iso'.isUniversal_iff.mp hL (le_refl 2) _)
        have hq' : N.gram 0 0 = 2 ∨ N.gram 0 0 = 3 := by omega
        have chain : ∀ q (hq : 0 < q), N.gram 0 0 = q → L.Isometric
            (orthogonalSumFin (standardLattice 2)
            (orthogonalSumFin rootA2 (diagonalLatticeFin ![q]
            (fun i => by fin_cases i; exact hq)))) :=
          fun q hq h => iso'.trans ((Isometric.orthogonalSum_right _
            (Isometric.orthogonalSum_right _ (gram_eq_diagonal1 N hq h))).trans
            (isometric_orthogonalSumFin_orthogonalSumFin _ _ _))
        rcases hq' with h | h
        · exact ⟨_, by simp [list2], (chain 2 two_pos h).trans id_I2_A2_2⟩
        · exact ⟨_, by simp [list2], (chain 3 (by norm_num) h).trans id_I2_A2_3⟩
      · have iso' := hiso₀.trans (Isometric.orthogonalSum_right _ hiso)
        have hγ3 : γ ≤ 3 := by
          by_contra h
          push Not at h
          exact not_represents_23_P P h hP (iso'.isUniversal_iff.mp hL (le_refl 2) _)
        have hγ' : γ = 2 ∨ γ = 3 := by omega
        have chain : ∀ C : GramLattice (Fin 3), P.gram = C.gram →
            L.Isometric (orthogonalSumFin (standardLattice 2) C) := fun C h =>
          iso'.trans ((Isometric.orthogonalSum_right _ (isometric_of_gram_eq P C h)).trans
            (isometric_orthogonalSumFin _ _))
        rcases hγ' with rfl | rfl
        · refine ⟨_, by simp [list2], chain bracket21212 ?_⟩
          rw [hP]; ext i j; fin_cases i <;> fin_cases j <;> rfl
        · refine ⟨_, by simp [list2], chain bracket21213 ?_⟩
          rw [hP]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · exact ⟨by omega, fun hr => by omega⟩

end Classification

end KimKimOh
