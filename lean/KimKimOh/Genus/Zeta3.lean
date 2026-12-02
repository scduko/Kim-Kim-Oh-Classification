import QuadFormsKB.Literature.ConwaySloane.Mass.Table6RowsA

/-!
# `ζ_D(3)` for the determinants of `Classification.classNumberOne3`

The values of Conway–Sloane's `ζ_D(3)` (`zetaD`, `D = -d`) needed for the standard mass of the
senary lattices of class number 1, from Hanke's rows of Table 6 (`table6_1_3`, …, `table6_7_3`),
and `ζ_{-4} = ζ_{-1}` (`chiD_four_mul`).
-/

namespace KimKimOh.Zeta3

open QuadFormsKB.ConwaySloane.Mass
open scoped Real

theorem zeta3_1 : zetaD (-1) 3 = π ^ 3 / 32 := by
  have h := table6_1_3
  have hπ : π ^ 3 ≠ 0 := pow_ne_zero 3 Real.pi_ne_zero
  field_simp at h ⊢; linarith

theorem zeta3_2 : zetaD (-2) 3 = 3 * π ^ 3 / (64 * Real.sqrt 2) := by
  have h := table6_2_3
  have hπ : π ^ 3 ≠ 0 := pow_ne_zero 3 Real.pi_ne_zero
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp at h ⊢; linarith

theorem zeta3_3 : zetaD (-3) 3 = π ^ 3 / (18 * Real.sqrt 3) := by
  have h := table6_3_3
  have hπ : π ^ 3 ≠ 0 := pow_ne_zero 3 Real.pi_ne_zero
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp at h ⊢; linarith

theorem zeta3_4 : zetaD (-4) 3 = π ^ 3 / 32 := by
  rw [← zeta3_1]
  have h4 := hasSum_zetaD (D := -4) (by norm_num) (s := 3) (by norm_num)
  have h1 := hasSum_zetaD (D := -1) (by norm_num) (s := 3) (by norm_num)
  have e : (fun m : ℕ => (chiD (-4) m : ℝ) / (m : ℝ) ^ (3 : ℝ)) =
      fun m : ℕ => (chiD (-1) m : ℝ) / (m : ℝ) ^ (3 : ℝ) := by
    funext m
    rw [show (-4 : ℤ) = 4 * (-1) by norm_num, chiD_four_mul]
  rw [e] at h4
  exact h4.unique h1

theorem zeta3_5 : zetaD (-5) 3 = 3 * π ^ 3 / (40 * Real.sqrt 5) := by
  have h := table6_5_3
  have hπ : π ^ 3 ≠ 0 := pow_ne_zero 3 Real.pi_ne_zero
  have hs : Real.sqrt 5 ≠ 0 := by positivity
  field_simp at h ⊢; linarith

theorem zeta3_7 : zetaD (-7) 3 = 4 * π ^ 3 / (49 * Real.sqrt 7) := by
  have h := table6_7_3
  have hπ : π ^ 3 ≠ 0 := pow_ne_zero 3 Real.pi_ne_zero
  have hs : Real.sqrt 7 ≠ 0 := by positivity
  field_simp at h ⊢; linarith

end KimKimOh.Zeta3
