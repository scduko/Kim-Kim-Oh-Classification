import KimKimOh.Classification.Sufficiency6.Code10
import KimKimOh.Classification.Sufficiency8.Embed
import KimKimOh.Classification.LatticesE

/-!
# Sublattices of `I₁₀`, and even sublattices of `I₁₁`, of rank 6 are represented by `E₆ ⊥ I₇`

* `represents_I10`: a word `v` of weight 3 to 5 in the annihilator modulo 2
  (`exists_weight_three_five`) puts the rows on its support in `D_{weight v} ⊆ D₅ ⊂ E₆` (`P6`:
  `2eᵢ ↦` five orthogonal vectors of norm 4 of `E₆`, congruent modulo 2) and the other rows, at most
  7, in `I₇` (`represents_of_even_rows_general`).
* `represents_I11_even`: if the columns of `X : ℤ^{11×6}` have even sums, `𝟙` is in the annihilator,
  and it has a word of weight 4 to 7 (`exists_weight_four_seven`): a word `v` of weight 3 to 5
  vanishing at the first coordinate (from `ℤ^{10×6}`), and if `weight v = 3`, a word `u ≠ 0, 𝟙 + v`
  vanishing on the support of `v`: `u` or `u + 𝟙 + v` (of weight `8 − weight u`) has weight 4 to 7.
  Then `v` or `𝟙 + v` has weight 4 or 5.
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency6

open GramLattice EvenCoords Classification.Sufficiency8

/-- The Gram matrix of `E₆` (`rootE6`). -/
def G6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0, -1, 0, 0, 0; 0, 2, 0, -1, 0, 0; -1, 0, 2, -1, 0, 0; 0, -1, -1, 2, -1, 0;
    0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, -1, 2]

/-- `2 eᵢ ∈ D₅ ⊂ E₆`: `x ↦ P6 x / 2` maps `D₅` into `E₆` (`scripts/classification/oh6/p6.py`). -/
def P6 : Matrix (Fin 6) (Fin 5) ℤ :=
  !![-2, 0, 0, 0, 0; -2, -2, 0, 0, 0; -2, -2, 0, 0, 0; -3, -3, -1, -1, -1; -2, -2, -2, 0, 0;
    -1, -1, -1, -1, 1]

theorem P6_gram : P6ᵀ * G6 * P6 = (4 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by decide +kernel

theorem P6_row : ∀ a b, 2 ∣ P6 a b - P6 a 0 := by decide

/-! ### `E₆ ⊥ I₇` -/

/-- The `E₆` coordinates of `E₆ ⊥ I₇`. -/
def SA : Matrix (Fin 6) (Fin 13) ℤ :=
  Matrix.of fun (a : Fin 6) (r : Fin 13) => if r.val = a.val then 1 else 0

/-- The `I₇` coordinates of `E₆ ⊥ I₇`. -/
def SB : Matrix (Fin 7) (Fin 13) ℤ :=
  Matrix.of fun (a : Fin 7) (r : Fin 13) => if r.val = a.val + 6 then 1 else 0

theorem gramE6I7_split : (orthogonalSumFin rootE6 (standardLattice 7)).gram =
    SAᵀ * G6 * SA + SBᵀ * SB := by
  decide +kernel

theorem SA_SA : SA * SAᵀ = 1 := by decide +kernel
theorem SA_SB : SA * SBᵀ = 0 := by decide +kernel
theorem SB_SA : SB * SAᵀ = 0 := by decide +kernel
theorem SB_SB : SB * SBᵀ = 1 := by decide +kernel

/-- `E₆ ⊥ I₇` represents `Aᵀ G₆ A + Bᵀ B`. -/
theorem represents_E6I7 {n : ℕ} (S : GramLattice (Fin n)) (A : Matrix (Fin 6) (Fin n) ℤ)
    (B : Matrix (Fin 7) (Fin n) ℤ) (h : Aᵀ * G6 * A + Bᵀ * B = S.gram) :
    (orthogonalSumFin rootE6 (standardLattice 7)).Represents S := by
  set X := SAᵀ * A + SBᵀ * B
  have hA : SA * X = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, SA_SA, SA_SB, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  have hB : SB * X = B := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, SB_SA, SB_SB, Matrix.one_mul,
      Matrix.zero_mul, zero_add]
  refine ⟨X, ?_⟩
  rw [gramE6I7_split, ← h, ← hA, ← hB]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]

/-! ### `I₁₀` -/

/-- **Sublattices of `I₁₀` of rank 6** are represented by `E₆ ⊥ I₇`. -/
theorem represents_I10 (X : Matrix (Fin 10) (Fin 6) ℤ) :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℤ) (B : Matrix (Fin 7) (Fin 6) ℤ),
    Aᵀ * G6 * A + Bᵀ * B = Xᵀ * X := by
  obtain ⟨v, hv, h3, h5⟩ := exists_weight_three_five X
  refine represents_of_even_rows_general G6 P6 P6_gram P6_row X
    (Finset.univ.filter fun i => v i ≠ 0) h5 ?_
    fun k => by simpa [Finset.sum_filter] using even_support_sum hv k
  rw [Finset.card_compl, Fintype.card_fin]
  unfold weight at h3
  omega

/-! ### Even sublattices of `I₁₁` -/

theorem overlap_one {m : ℕ} (v : Fin m → ZMod 2) : overlap (fun _ => 1) v = weight v := by
  rw [overlap, weight_eq_sum]
  simp

theorem weight_cons_zero {m : ℕ} (v : Fin m → ZMod 2) :
    weight (Fin.cons 0 v : Fin (m + 1) → ZMod 2) = weight v := by
  rw [weight_eq_sum, weight_eq_sum, Fin.sum_univ_succ]
  simp

/-- **A word of weight 4 to 7** in the annihilator of `X : ℤ^{11×6}` with even column sums. -/
theorem exists_weight_four_seven (X : Matrix (Fin 11) (Fin 6) ℤ) (hev : ∀ j, 2 ∣ ∑ i, X i j) :
    ∃ v ∈ annihilator X, 4 ≤ weight v ∧ weight v ≤ 7 := by
  classical
  set one : Fin 11 → ZMod 2 := fun _ => 1 with hone
  have h1 : one ∈ annihilator X := by
    rw [mem_annihilator]
    intro j
    simp only [hone, one_mul]
    rw [← Int.cast_sum]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hev j)
  -- a word of weight 3 to 5 vanishing at `0`
  obtain ⟨v', hv', h3, h5⟩ := exists_weight_three_five (Matrix.of fun (i : Fin 10) j => X i.succ j)
  set v : Fin 11 → ZMod 2 := Fin.cons 0 v' with hvdef
  have hv : v ∈ annihilator X := by
    rw [mem_annihilator] at hv' ⊢
    intro j
    rw [Fin.sum_univ_succ]
    simpa [v] using hv' j
  have hwt : weight v = weight v' := weight_cons_zero v'
  by_cases h4 : 4 ≤ weight v
  · exact ⟨v, hv, h4, by omega⟩
  -- `weight v = 3`, with support `{p, q, r}`
  have hw3 : (Finset.univ.filter fun i => v i ≠ 0).card = 3 := by
    show weight v = 3
    omega
  obtain ⟨p, q, r, hpq, hpr, hqr, hT⟩ := Finset.card_eq_three.mp hw3
  have hsupp : ∀ k, v k ≠ 0 ↔ k = p ∨ k = q ∨ k = r := fun k => by
    have := congrArg (k ∈ ·) hT
    simpa using this
  have hv1 : ∀ k, v k ≠ 0 → v k = 1 := fun k h => by
    rcases zmod2_cases (v k) with h' | h'
    · exact absurd h' h
    · exact h'
  -- the words vanishing at `p, q, r`
  have hA : 4 ≤ (annihilator (augment (augment (augment X p) q) r)).card := by
    simpa using card_annihilator (augment (augment (augment X p) q) r)
  have hw : one + v ∈ annihilator (augment (augment (augment X p) q) r) := by
    rw [mem_annihilator_augment, mem_annihilator_augment, mem_annihilator_augment]
    refine ⟨⟨⟨add_mem_annihilator h1 hv, ?_⟩, ?_⟩, ?_⟩ <;>
      simp only [Pi.add_apply, hone] <;>
      rw [hv1 _ ((hsupp _).mpr (by simp))] <;> decide
  obtain ⟨u, hu, hu0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, one + v})
    (t := annihilator (augment (augment (augment X p) q) r))
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu0
  rw [mem_annihilator_augment, mem_annihilator_augment, mem_annihilator_augment] at hu
  have hwov : weight (one + v) = 8 := by
    have := weight_add one v
    rw [overlap_one] at this
    have h11 : weight one = 11 := by simp [weight, hone]
    omega
  have hovl : overlap u (one + v) = weight u := by
    rw [overlap, weight_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases huk : u k = 0
    · simp [huk]
    · have hk : v k = 0 := by
        by_contra hvk
        rcases (hsupp k).mp hvk with rfl | rfl | rfl
        · exact huk hu.1.1.2
        · exact huk hu.1.2
        · exact huk hu.2
      simp [huk, hk, hone]
  have hsum := weight_add u (one + v)
  rw [hovl, hwov] at hsum
  have hupos := weight_pos hu0.1
  by_cases hu4 : 4 ≤ weight u ∧ weight u ≤ 7
  · exact ⟨u, hu.1.1.1, hu4⟩
  · have hle : weight u ≤ 3 ∨ 8 ≤ weight u := by omega
    rcases hle with hle | hle
    · exact ⟨u + (one + v), add_mem_annihilator hu.1.1.1 (add_mem_annihilator h1 hv),
        by omega, by omega⟩
    · have h0 : weight (u + (one + v)) = 0 := by omega
      have : u + (one + v) = 0 := by
        by_contra hne
        have := weight_pos hne
        omega
      exact absurd (add_eq_zero_iff2.mp this) hu0.2

/-- **Even sublattices of `I₁₁` of rank 6** are represented by `E₆ ⊥ I₇`. -/
theorem represents_I11_even (X : Matrix (Fin 11) (Fin 6) ℤ) (hev : ∀ j, 2 ∣ ∑ i, X i j) :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℤ) (B : Matrix (Fin 7) (Fin 6) ℤ),
    Aᵀ * G6 * A + Bᵀ * B = Xᵀ * X := by
  classical
  obtain ⟨v, hv, h4, h7⟩ := exists_weight_four_seven X hev
  -- a word of weight 4 or 5: `v` or `𝟙 + v`
  obtain ⟨w, hw, hw4, hw5⟩ : ∃ w ∈ annihilator X, 4 ≤ weight w ∧ weight w ≤ 5 := by
    by_cases h5 : weight v ≤ 5
    · exact ⟨v, hv, h4, h5⟩
    · have h1 : (fun _ => (1 : ZMod 2)) ∈ annihilator X := by
        rw [mem_annihilator]
        intro j
        simp only [one_mul]
        rw [← Int.cast_sum]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hev j)
      have := weight_add (fun _ => (1 : ZMod 2)) v
      rw [overlap_one] at this
      have h11 : weight (fun _ : Fin 11 => (1 : ZMod 2)) = 11 := by simp [weight]
      exact ⟨_, add_mem_annihilator h1 hv, by omega, by omega⟩
  refine represents_of_even_rows_general G6 P6 P6_gram P6_row X
    (Finset.univ.filter fun i => w i ≠ 0) hw5 ?_
    fun k => by simpa [Finset.sum_filter] using even_support_sum hw k
  rw [Finset.card_compl, Fintype.card_fin]
  unfold weight at hw4
  omega

end KimKimOh.Classification.Sufficiency6
