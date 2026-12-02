import KimKimOh.TermLifts

/-!
# Normalizing the signs of the last column (`app:bounded`)

The enumeration of last columns assumes `d ≥ 0`, `e ≥ 0` if `d = 0`, and `a e ≥ b d` if `b = 0`
or `2 b = a` (`Form3.Normal`). A reduced maximal ternary has an isometric one with the same leading
block, reduced, maximal and normalized (`exists_normal`): negate `e₃`; then, if `b = 0`, negate
`e₂`, or, if `2 b = a`, replace `e₂` by `e₁ - e₂`.
-/

namespace KimKimOh

open GramLattice Matrix

/-- `e₃ ↦ -e₃`. -/
def Form3.negE3 (g : Form3) : Form3 := ⟨g.a, g.b, g.c, -g.d, -g.e, g.f⟩

/-- `e₂ ↦ -e₂`. -/
def Form3.negE2 (g : Form3) : Form3 := ⟨g.a, -g.b, g.c, g.d, -g.e, g.f⟩

/-- `e₂ ↦ e₁ - e₂`. -/
def Form3.shear (g : Form3) : Form3 := ⟨g.a, g.a - g.b, g.a - 2 * g.b + g.c, g.d, g.d - g.e, g.f⟩

theorem Form3.negE3_reduced {g : Form3} (h : g.IsReduced) : g.negE3.IsReduced where
  b_nonneg := h.b_nonneg
  two_b_le_a := h.two_b_le_a
  a_le_c := h.a_le_c
  two_d_le := by simpa [Form3.negE3] using h.two_d_le
  two_mu_le := by
    have := h.two_mu_le
    simp only [Form3.negE3, Form3.delta] at this ⊢
    rw [show g.a * -g.e - g.b * -g.d = -(g.a * g.e - g.b * g.d) by ring, abs_neg]; exact this
  a_le_f := h.a_le_f
  delta_le_proj := by simpa [Form3.negE3, Form3.delta] using h.delta_le_proj
  height := by
    have := h.height
    simp only [Form3.negE3, Form3.det, Form3.delta] at this ⊢; linarith
  a_le_eval := fun x y z hne => by
    have := h.a_le_eval x y (-z) (by intro h'; apply hne; simp_all)
    simp only [Form3.negE3, Form3.eval] at this ⊢; linarith

theorem Form3.negE2_reduced {g : Form3} (h : g.IsReduced) (hb : g.b = 0) : g.negE2.IsReduced where
  b_nonneg := by simp [Form3.negE2, hb]
  two_b_le_a := by have := h.two_b_le_a; simp [Form3.negE2, hb] at this ⊢; linarith
  a_le_c := h.a_le_c
  two_d_le := h.two_d_le
  two_mu_le := by
    have := h.two_mu_le
    simp only [Form3.negE2, Form3.delta, hb] at this ⊢
    rw [show g.a * -g.e - -0 * g.d = -(g.a * g.e - 0 * g.d) by ring, abs_neg]; simpa using this
  a_le_f := h.a_le_f
  delta_le_proj := by simpa [Form3.negE2, Form3.delta] using h.delta_le_proj
  height := by
    have := h.height
    simp only [Form3.negE2, Form3.det, Form3.delta] at this ⊢; linarith
  a_le_eval := fun x y z hne => by
    have := h.a_le_eval x (-y) z (by intro h'; apply hne; simp_all)
    simp only [Form3.negE2, Form3.eval] at this ⊢; linarith

theorem Form3.shear_reduced {g : Form3} (h : g.IsReduced) (hb : 2 * g.b = g.a) :
    g.shear.IsReduced where
  b_nonneg := by have := h.two_b_le_a; have := h.b_nonneg; simp only [Form3.shear]; linarith
  two_b_le_a := by have := h.b_nonneg; simp only [Form3.shear]; linarith
  a_le_c := by have := h.a_le_c; simp only [Form3.shear]; linarith
  two_d_le := h.two_d_le
  two_mu_le := by
    have := h.two_mu_le
    simp only [Form3.shear, Form3.delta] at this ⊢
    rw [show g.a * (g.d - g.e) - (g.a - g.b) * g.d = -(g.a * g.e - g.b * g.d) by ring, abs_neg,
      show g.a * (g.a - 2 * g.b + g.c) - (g.a - g.b) * (g.a - g.b) = g.a * g.c - g.b * g.b by ring]
    exact this
  a_le_f := h.a_le_f
  delta_le_proj := by
    have := h.delta_le_proj
    simp only [Form3.shear, Form3.delta] at this ⊢
    linarith
  height := by
    have := h.height
    have e1 : g.shear.delta = g.delta := by simp only [Form3.shear, Form3.delta]; ring
    have e2 : g.shear.det = g.det := by simp only [Form3.shear, Form3.det, Form3.delta]; ring
    rw [e1, e2]; exact this
  a_le_eval := fun x y z hne => by
    have := h.a_le_eval (x + y) (-y) z (by
      intro h'; apply hne; simp only [Prod.mk.injEq] at h' ⊢; omega)
    simp only [Form3.shear, Form3.eval] at this ⊢; linarith

/-! ### The transforms as changes of basis -/

theorem isUnit_det_of_eq {W : Matrix (Fin 3) (Fin 3) ℤ} {u : ℤ} (h : W.det = u)
    (hu : u = 1 ∨ u = -1) :
    IsUnit W.det := by
  rw [h]; rcases hu with rfl | rfl
  · exact isUnit_one
  · exact isUnit_one.neg

theorem conj_negE3 (S : GramLattice (Fin 3)) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℤ) (hW : IsUnit W.det),
      Form3.ofLattice (S.conj W hW) = (Form3.ofLattice S).negE3 := by
  refine ⟨!![1, 0, 0; 0, 1, 0; 0, 0, -1],
    isUnit_det_of_eq (u := -1) (by simp [Matrix.det_fin_three]) (Or.inr rfl), ?_⟩
  have h10 := S.gram_comm 1 0; have h20 := S.gram_comm 2 0; have h21 := S.gram_comm 2 1
  ext <;> simp [Form3.ofMatrix, Form3.negE3, conj_gram, Matrix.mul_apply, Fin.sum_univ_three]

theorem conj_negE2 (S : GramLattice (Fin 3)) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℤ) (hW : IsUnit W.det),
      Form3.ofLattice (S.conj W hW) = (Form3.ofLattice S).negE2 := by
  refine ⟨!![1, 0, 0; 0, -1, 0; 0, 0, 1],
    isUnit_det_of_eq (u := -1) (by simp [Matrix.det_fin_three]) (Or.inr rfl), ?_⟩
  have h10 := S.gram_comm 1 0; have h20 := S.gram_comm 2 0; have h21 := S.gram_comm 2 1
  ext <;> simp [Form3.ofMatrix, Form3.negE2, conj_gram, Matrix.mul_apply, Fin.sum_univ_three]

theorem conj_shear (S : GramLattice (Fin 3)) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℤ) (hW : IsUnit W.det),
      Form3.ofLattice (S.conj W hW) = (Form3.ofLattice S).shear := by
  refine ⟨!![1, 1, 0; 0, -1, 0; 0, 0, 1],
    isUnit_det_of_eq (u := -1) (by simp [Matrix.det_fin_three]) (Or.inr rfl), ?_⟩
  have h10 := S.gram_comm 1 0; have h20 := S.gram_comm 2 0; have h21 := S.gram_comm 2 1
  ext <;> simp [Form3.ofMatrix, Form3.shear, conj_gram, Matrix.mul_apply, Fin.sum_univ_three, h10,
    h20, h21] <;> ring

/-- A transform realized by a change of basis keeps maximality, and represents `S`. -/
theorem transform_lattice (S : GramLattice (Fin 3)) (hmax : IsMaximal S.gram) {T : Form3 → Form3}
    (hT : ∃ (W : Matrix (Fin 3) (Fin 3) ℤ) (hW : IsUnit W.det),
    Form3.ofLattice (S.conj W hW) = T (Form3.ofLattice S)) :
    ∃ S' : GramLattice (Fin 3), IsMaximal S'.gram ∧ Form3.ofLattice S' = T (Form3.ofLattice S) ∧
        S'.Represents S := by
  obtain ⟨W, hW, h⟩ := hT
  exact ⟨S.conj W hW, isMaximal_conj hmax W hW, h, conj_represents S W hW⟩

/-- **Normalized signs.** A reduced maximal ternary has an isometric one with the same leading
block, reduced, maximal and with normalized signs. -/
theorem exists_normal (S : GramLattice (Fin 3)) (hmax : IsMaximal S.gram)
    (hred : (Form3.ofLattice S).IsReduced) :
    ∃ S' : GramLattice (Fin 3), IsMaximal S'.gram ∧ (Form3.ofLattice S').IsReduced ∧
      (Form3.ofLattice S').Normal ∧
      (Form3.ofLattice S').a = (Form3.ofLattice S).a ∧ (Form3.ofLattice S').b =
      (Form3.ofLattice S).b ∧
      (Form3.ofLattice S').c = (Form3.ofLattice S).c ∧ S'.Represents S := by
  -- the signs of `d` and `e`
  obtain ⟨S₁, hmax₁, hred₁, hd₁, he₁, ha₁, hb₁, hc₁, hrep₁⟩ : ∃ S₁ : GramLattice (Fin 3),
      IsMaximal S₁.gram ∧ (Form3.ofLattice S₁).IsReduced ∧ 0 ≤ (Form3.ofLattice S₁).d ∧
      ((Form3.ofLattice S₁).d = 0 → 0 ≤ (Form3.ofLattice S₁).e) ∧ (Form3.ofLattice S₁).a =
          (Form3.ofLattice S).a ∧
      (Form3.ofLattice S₁).b = (Form3.ofLattice S).b ∧ (Form3.ofLattice S₁).c =
          (Form3.ofLattice S).c ∧ S₁.Represents S := by
    by_cases hneg : (Form3.ofLattice S).d < 0 ∨
        ((Form3.ofLattice S).d = 0 ∧ (Form3.ofLattice S).e < 0)
    · obtain ⟨S₁, hm, ht, hr⟩ := transform_lattice S hmax (conj_negE3 S)
      refine ⟨S₁, hm, ht ▸ Form3.negE3_reduced hred, ?_, ?_, ?_, ?_, ?_, hr⟩ <;>
        rw [ht] <;> simp only [Form3.negE3] <;> omega
    · push Not at hneg
      exact ⟨S, hmax, hred, by omega, fun h0 => hneg.2 h0, rfl, rfl, rfl, Represents.refl S⟩
  -- the case `b = 0` or `2 b = a` with `a e < b d`
  by_cases hviol : ((Form3.ofLattice S₁).b = 0 ∨ 2 * (Form3.ofLattice S₁).b =
      (Form3.ofLattice S₁).a) ∧
      (Form3.ofLattice S₁).a * (Form3.ofLattice S₁).e <
      (Form3.ofLattice S₁).b * (Form3.ofLattice S₁).d
  · obtain ⟨hcase, hlt⟩ := hviol
    have ha0 := a_pos S₁
    by_cases hb0 : (Form3.ofLattice S₁).b = 0
    · obtain ⟨S₂, hm, ht, hr⟩ := transform_lattice S₁ hmax₁ (conj_negE2 S₁)
      refine ⟨S₂, hm, ht ▸ Form3.negE2_reduced hred₁ hb0, ?_, ?_, ?_, ?_, hr.trans hrep₁⟩
      · rw [ht]
        refine ⟨by simpa [Form3.negE2] using hd₁, fun _ => ?_, fun _ => ?_⟩ <;>
          simp only [Form3.negE2] <;> rw [hb0] at hlt <;> nlinarith
      · rw [ht, ← ha₁]; rfl
      · rw [ht, ← hb₁]; simp [Form3.negE2, hb0]
      · rw [ht, ← hc₁]; rfl
    · have h2b : 2 * (Form3.ofLattice S₁).b = (Form3.ofLattice S₁).a := by tauto
      obtain ⟨S₂, hm, ht, hr⟩ := transform_lattice S₁ hmax₁ (conj_shear S₁)
      refine ⟨S₂, hm, ht ▸ Form3.shear_reduced hred₁ h2b, ?_, ?_, ?_, ?_, hr.trans hrep₁⟩
      · rw [ht]
        refine ⟨by simpa [Form3.shear] using hd₁, fun hd0 => ?_, fun _ => ?_⟩
        · simp only [Form3.shear] at hd0 ⊢
          rw [hd0] at hlt; nlinarith
        · simp only [Form3.shear]
          nlinarith
      · rw [ht, ← ha₁]; rfl
      · rw [ht, ← hb₁]; simp only [Form3.shear]; linarith
      · rw [ht, ← hc₁]; simp only [Form3.shear]; linarith
  · push Not at hviol
    exact ⟨S₁, hmax₁, hred₁, ⟨hd₁, he₁, fun h' => by have := hviol h'; linarith⟩, ha₁, hb₁, hc₁,
      hrep₁⟩

end KimKimOh
