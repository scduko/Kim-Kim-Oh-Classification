import KimKimOh.Classification.Orth

/-!
# Vectors of given norm in `Iₖ`

`vectorsOfNorm k n` lists the integer vectors `x ∈ ℤᵏ` with `Σ xᵢ² = n` (`mem_vectorsOfNorm`).
Finite statements about short vectors of `Iₖ` then become kernel checks over these lists.
-/

namespace KimKimOh

/-- The integers `-s, …, s`. -/
def intRange (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map fun i : ℕ => (i : ℤ) - s

theorem mem_intRange {s : ℕ} {a : ℤ} : a ∈ intRange s ↔ -(s : ℤ) ≤ a ∧ a ≤ s := by
  simp only [intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(a + s).toNat, by omega, by omega⟩

/-- The integer vectors of `ℤᵏ` with `Σ xᵢ² = n`. -/
def vectorsOfNorm : (k : ℕ) → ℕ → List (Fin k → ℤ)
  | 0, n => if n = 0 then [fun i => i.elim0] else []
  | k + 1, n => (intRange (Nat.sqrt n)).flatMap fun a =>
      if a.natAbs ^ 2 ≤ n then (vectorsOfNorm k (n - a.natAbs ^ 2)).map (Fin.cons a) else []

theorem natAbs_sq_cast (a : ℤ) : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
  rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]

theorem mem_vectorsOfNorm : ∀ {k n : ℕ} {x : Fin k → ℤ},
    x ∈ vectorsOfNorm k n ↔ ∑ i, x i ^ 2 = (n : ℤ)
  | 0, n, x => by
    simp only [vectorsOfNorm, Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true, List.mem_singleton, Nat.cast_zero, iff_true]
      funext i
      exact i.elim0
    · simp [hn]
      omega
  | k + 1, n, x => by
    rw [Fin.sum_univ_succ]
    simp only [vectorsOfNorm, List.mem_flatMap]
    constructor
    · rintro ⟨a, -, hx⟩
      split_ifs at hx with ha
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        rw [mem_vectorsOfNorm] at hv
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hv, Nat.cast_sub ha, natAbs_sq_cast]
        ring
      · simp at hx
    · intro h
      set a := x 0
      have hrest : 0 ≤ ∑ i : Fin k, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have ha : a.natAbs ^ 2 ≤ n := by
        have h' : ((a.natAbs ^ 2 : ℕ) : ℤ) ≤ n := by rw [natAbs_sq_cast]; linarith
        exact_mod_cast h'
      have hs : a.natAbs ≤ Nat.sqrt n := Nat.le_sqrt'.mpr ha
      refine ⟨a, mem_intRange.mpr (by omega), ?_⟩
      simp only [ha, ite_true]
      refine List.mem_map.mpr ⟨Fin.tail x, ?_, Fin.cons_self_tail x⟩
      rw [mem_vectorsOfNorm, Nat.cast_sub ha, natAbs_sq_cast]
      simp only [Fin.tail]
      linarith

/-- A vector of `Iₖ` of norm `n` is on the list. -/
theorem mem_vectorsOfNorm_of_quadraticForm {k n : ℕ} {x : Fin k → ℤ}
    (h : (standardLattice k).quadraticForm x = n) :
    x ∈ vectorsOfNorm k n := by
  rw [mem_vectorsOfNorm, ← standard_quadraticForm]
  exact h

end KimKimOh
