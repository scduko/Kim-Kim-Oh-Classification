import KimKimOh.Classification.Extend
import KimKimOh.Classification.ExceptionalData
import KimKimOh.Classification.LatticesE

/-!
# `E₆` and `E₇`: classes, the values of the dual form, maximality

For `R = E₆` (`p = 3`) and `R = E₇` (`p = 2`), with `A = adj R = p R⁻¹` and the end node `e` of the
long arm (the minuscule weight):

* every `w ∈ ℤᵏ` is `r e + R b` with `0 ≤ r < p` (`exists_class`);
* `(r e + R a)ᵀ A (r e + R a) = r² A_ee + 2 r p a_e + p aᵀ R a` (`val_class`), so, since `R` is
  even, `wᵀ A w ≡ 0` or `4 (mod 6)` for `E₆` (`A_ee = 4`) and `≡ 0` or `3 (mod 4)` for `E₇`
  (`A_ee = 3`); it is `≡ 0` only in the class of `0` (`val6_cases`, `val7_cases`).

Rationally `wᵀ A w / p` is the norm of the dual vector `R⁻¹ w`, so these are the minima `4/3` and
`3/2` of the nontrivial classes of `E₆^#` and `E₇^#` (as in Tau Ceti's
`TauCeti.IntegralLattice.isLeast_form_self_typeE₆MinusculeWeightClass`). Consequences:

* `maxE6`, `maxE7`: `E₆` and `E₇` have no integral overlattice of index `p`;
* `not_represents_standard_E6`, `not_represents_standard_E7`: no `I_k` represents `E₆` or `E₇`. A
  unit vector `eᵢ` has `p · 1 ≥ wᵀ A w` (`schurD_nonneg`), which forces `w = 0`.
-/

namespace KimKimOh

open Matrix GramLattice

set_option maxRecDepth 10000

/-! ### Classes and values -/

/-- **Classes modulo `R ℤᵏ`.** From `R B + e cᵀ = 1` and `R b⋆ = p e`. -/
theorem exists_class {k : ℕ} (R B : Matrix (Fin k) (Fin k) ℤ) (c : Fin k → ℤ) (e : Fin k)
    (hB : R * B + Matrix.of (fun i j => if i = e then c j else 0) = 1) {p : ℤ} (hp : 0 < p)
    (bstar : Fin k → ℤ) (hstar : R *ᵥ bstar = p • Pi.single e 1) (v : Fin k → ℤ) :
    ∃ (r : ℤ) (b : Fin k → ℤ), 0 ≤ r ∧ r < p ∧ v = r • Pi.single e 1 + R *ᵥ b := by
  have hE : (Matrix.of (fun i j => if i = e then c j else 0) : Matrix (Fin k) (Fin k) ℤ) *ᵥ v =
      (c ⬝ᵥ v) • Pi.single e 1 := by
    funext i
    by_cases hi : i = e
    · subst hi
      simp [mulVec, dotProduct]
    · simp [mulVec, dotProduct, hi]
  have h1 : v = R *ᵥ (B *ᵥ v) + (c ⬝ᵥ v) • Pi.single e 1 := by
    have := congrArg (· *ᵥ v) hB
    simp only [add_mulVec, one_mulVec, ← mulVec_mulVec, hE] at this
    exact this.symm
  refine ⟨(c ⬝ᵥ v) % p, B *ᵥ v + ((c ⬝ᵥ v) / p) • bstar, Int.emod_nonneg _ hp.ne',
    Int.emod_lt_of_pos _ hp, ?_⟩
  rw [mulVec_add, mulVec_smul, hstar, smul_smul]
  have hsplit : (c ⬝ᵥ v) • (Pi.single e 1 : Fin k → ℤ) =
      (c ⬝ᵥ v % p) • Pi.single e 1 + (c ⬝ᵥ v / p * p) • Pi.single e 1 := by
    rw [← add_smul]
    congr 1
    have := Int.emod_add_mul_ediv (c ⬝ᵥ v) p
    linarith
  calc v = R *ᵥ (B *ᵥ v) + (c ⬝ᵥ v) • Pi.single e 1 := h1
    _ = _ := by rw [hsplit]; abel

/-- **The values of the dual form by class.** -/
theorem val_class {k : ℕ} (R A : Matrix (Fin k) (Fin k) ℤ) (p : ℤ) (hAR : A * R = p • 1)
    (hA : Aᵀ = A) (e : Fin k) (a : Fin k → ℤ) (r : ℤ) :
    (r • Pi.single e 1 + R *ᵥ a) ⬝ᵥ (A *ᵥ (r • Pi.single e 1 + R *ᵥ a)) =
      r ^ 2 * A e e + 2 * r * p * a e + p * (a ⬝ᵥ (R *ᵥ a)) := by
  have hARa : A *ᵥ (R *ᵥ a) = p • a := by rw [mulVec_mulVec, hAR, smul_mulVec, one_mulVec]
  have hss : (Pi.single e (1 : ℤ)) ⬝ᵥ (A *ᵥ Pi.single e 1) = A e e := by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hsa : (Pi.single e (1 : ℤ)) ⬝ᵥ (A *ᵥ (R *ᵥ a)) = p * a e := by
    rw [hARa]
    simp [dotProduct, Pi.single_apply]
  have has : (R *ᵥ a) ⬝ᵥ (A *ᵥ Pi.single e 1) = p * a e := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, hARa]
    simp [dotProduct, Pi.single_apply]
  have haa : (R *ᵥ a) ⬝ᵥ (A *ᵥ (R *ᵥ a)) = p * (a ⬝ᵥ (R *ᵥ a)) := by
    rw [hARa, dotProduct_smul, dotProduct_comm, smul_eq_mul]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hss, hsa, has, haa]
  ring

/-- The adjugate from `A R = det R • 1`. -/
theorem adjugate_eq_of_mul {k : ℕ} {R A : Matrix (Fin k) (Fin k) ℤ} (hdet : R.det ≠ 0)
    (hAR : A * R = R.det • 1) : R.adjugate = A := by
  have h1 : (R.adjugate - A) * R = 0 := by rw [sub_mul, adjugate_mul, hAR, sub_self]
  have h2 : (R.adjugate - A) * (R * R.adjugate) = 0 := by rw [← Matrix.mul_assoc, h1, zero_mul]
  rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h2
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left hdet)

theorem quadraticForm_eq_dot {m : ℕ} (L : GramLattice (Fin m)) (a : Fin m → ℤ) :
    L.quadraticForm a = a ⬝ᵥ (L.gram *ᵥ a) :=
  rfl

/-! ### `E₆` -/

theorem rootE6_det : rootE6.gram.det = 3 := by
  have h := det_of_ldl (L := rootE6) rfl (by decide +kernel) (by decide +kernel)
  have h1 : (∏ i, ![(2 : ℚ), 2, 3 / 2, 5 / 6, 4 / 5, 3 / 4] i) = 3 := by
    simp [Fin.prod_univ_succ]
    norm_num
  exact_mod_cast h.trans h1

theorem adjugateE6_mul : adjE6 * rootE6.gram = (3 : ℤ) • 1 := by decide +kernel
theorem mul_adjugateE6 : rootE6.gram * adjE6 = (3 : ℤ) • 1 := by decide +kernel
theorem adjugateE6_symm : adjE6ᵀ = adjE6 := by decide +kernel
theorem adjugate_rootE6 : rootE6.gram.adjugate = adjE6 :=
  adjugate_eq_of_mul (by rw [rootE6_det]; norm_num) (by rw [rootE6_det]; exact adjugateE6_mul)
theorem classE6 : rootE6.gram * classB6 +
    Matrix.of (fun i j => if i = (5 : Fin 6) then classC6 j else 0) = 1 := by decide +kernel

theorem rootE6_even (a : Fin 6 → ℤ) : Even (a ⬝ᵥ (rootE6.gram *ᵥ a)) :=
  even_quadraticForm rootE6 (fun i => by fin_cases i <;> decide +kernel) a

theorem adjugateE6_nonneg (w : Fin 6 → ℤ) : 0 ≤ w ⬝ᵥ (adjE6 *ᵥ w) :=
  adjLatE6.quadraticForm_nonneg w

/-- **The values of the dual form of `E₆`.** Either `w ∈ E₆ ℤ⁶`, or `wᵀ A w ≡ 4 (mod 6)`. -/
theorem val6_cases (w : Fin 6 → ℤ) :
    (∃ b, w = rootE6.gram *ᵥ b ∧ w ⬝ᵥ (adjE6 *ᵥ w) = 3 * (b ⬝ᵥ (rootE6.gram *ᵥ b))) ∨
      w ⬝ᵥ (adjE6 *ᵥ w) % 6 = 4 := by
  obtain ⟨r, b, hr0, hr3, rfl⟩ := exists_class rootE6.gram classB6 classC6 5 classE6
    (show (0 : ℤ) < 3 by norm_num) (adjE6 *ᵥ Pi.single 5 1)
    (by rw [mulVec_mulVec, mul_adjugateE6, smul_mulVec, one_mulVec]) w
  rw [val_class _ _ 3 adjugateE6_mul adjugateE6_symm]
  obtain ⟨m, hm⟩ := rootE6_even b
  have hA : adjE6 5 5 = 4 := by decide +kernel
  rw [hA, hm]
  interval_cases r
  · left
    exact ⟨b, by simp, by simp [hm]⟩
  · right; omega
  · right; omega

theorem val6_eq_zero {w : Fin 6 → ℤ} (h : w ⬝ᵥ (adjE6 *ᵥ w) = 0) : w = 0 := by
  rcases val6_cases w with ⟨b, rfl, hb⟩ | h4
  · have : rootE6.quadraticForm b = 0 := by rw [quadraticForm_eq_dot]; omega
    rw [(rootE6.quadraticForm_eq_zero_iff).mp this, mulVec_zero]
  · omega

/-- **`E₆` is maximal at 3.** -/
theorem maxE6 : MaximalAt rootE6.gram 3 := by
  intro α hα h9
  choose γ hγ using hα
  have hRα : rootE6.gram *ᵥ α = (3 : ℤ) • γ := funext fun i => by simp [hγ i]
  have hαγ : α = adjE6 *ᵥ γ := by
    have : (3 : ℤ) • α = (3 : ℤ) • (adjE6 *ᵥ γ) := by
      rw [← mulVec_smul, ← hRα, mulVec_mulVec, adjugateE6_mul, smul_mulVec, one_mulVec]
    exact smul_right_injective _ (by norm_num) this
  have hval : α ⬝ᵥ (rootE6.gram *ᵥ α) = 3 * (γ ⬝ᵥ (adjE6 *ᵥ γ)) := by
    rw [hRα, dotProduct_smul, hαγ, dotProduct_comm, smul_eq_mul]
  rw [hval] at h9
  rcases val6_cases γ with ⟨b, rfl, -⟩ | h4
  · intro i
    rw [hαγ, mulVec_mulVec, adjugateE6_mul, smul_mulVec, one_mulVec]
    simp
  · exfalso
    obtain ⟨c, hc⟩ := h9
    omega

/-! ### `E₇` -/

theorem rootE7_det : rootE7.gram.det = 2 := by
  have h := det_of_ldl (L := rootE7) rfl (by decide +kernel) (by decide +kernel)
  have h1 : (∏ i, ![(2 : ℚ), 2, 3 / 2, 5 / 6, 4 / 5, 3 / 4, 2 / 3] i) = 2 := by
    simp [Fin.prod_univ_succ]
    norm_num
  exact_mod_cast h.trans h1

theorem adjugateE7_mul : adjE7 * rootE7.gram = (2 : ℤ) • 1 := by decide +kernel
theorem mul_adjugateE7 : rootE7.gram * adjE7 = (2 : ℤ) • 1 := by decide +kernel
theorem adjugateE7_symm : adjE7ᵀ = adjE7 := by decide +kernel
theorem adjugate_rootE7 : rootE7.gram.adjugate = adjE7 :=
  adjugate_eq_of_mul (by rw [rootE7_det]; norm_num) (by rw [rootE7_det]; exact adjugateE7_mul)
theorem classE7 : rootE7.gram * classB7 +
    Matrix.of (fun i j => if i = (6 : Fin 7) then classC7 j else 0) = 1 := by decide +kernel

theorem rootE7_even (a : Fin 7 → ℤ) : Even (a ⬝ᵥ (rootE7.gram *ᵥ a)) :=
  even_quadraticForm rootE7 (fun i => by fin_cases i <;> decide +kernel) a

theorem adjugateE7_nonneg (w : Fin 7 → ℤ) : 0 ≤ w ⬝ᵥ (adjE7 *ᵥ w) :=
  adjLatE7.quadraticForm_nonneg w

/-- **The values of the dual form of `E₇`.** Either `w ∈ E₇ ℤ⁷`, or `wᵀ A w ≡ 3 (mod 4)`. -/
theorem val7_cases (w : Fin 7 → ℤ) :
    (∃ b, w = rootE7.gram *ᵥ b ∧ w ⬝ᵥ (adjE7 *ᵥ w) = 2 * (b ⬝ᵥ (rootE7.gram *ᵥ b))) ∨
      (∃ b, w = Pi.single 6 1 + rootE7.gram *ᵥ b ∧ w ⬝ᵥ (adjE7 *ᵥ w) % 4 = 3) := by
  obtain ⟨r, b, hr0, hr2, rfl⟩ := exists_class rootE7.gram classB7 classC7 6 classE7
    (show (0 : ℤ) < 2 by norm_num) (adjE7 *ᵥ Pi.single 6 1)
    (by rw [mulVec_mulVec, mul_adjugateE7, smul_mulVec, one_mulVec]) w
  rw [val_class _ _ 2 adjugateE7_mul adjugateE7_symm]
  obtain ⟨m, hm⟩ := rootE7_even b
  have hA : adjE7 6 6 = 3 := by decide +kernel
  rw [hA, hm]
  interval_cases r
  · left
    exact ⟨b, by simp, by simp [hm]⟩
  · right
    exact ⟨b, by simp, by omega⟩

theorem val7_eq_zero {w : Fin 7 → ℤ} (h : w ⬝ᵥ (adjE7 *ᵥ w) = 0) : w = 0 := by
  rcases val7_cases w with ⟨b, rfl, hb⟩ | ⟨b, -, h3⟩
  · have : rootE7.quadraticForm b = 0 := by rw [quadraticForm_eq_dot]; omega
    rw [(rootE7.quadraticForm_eq_zero_iff).mp this, mulVec_zero]
  · omega

/-- **`E₇` is maximal at 2.** -/
theorem maxE7 : MaximalAt rootE7.gram 2 := by
  intro α hα h4
  choose γ hγ using hα
  have hRα : rootE7.gram *ᵥ α = (2 : ℤ) • γ := funext fun i => by simp [hγ i]
  have hαγ : α = adjE7 *ᵥ γ := by
    have : (2 : ℤ) • α = (2 : ℤ) • (adjE7 *ᵥ γ) := by
      rw [← mulVec_smul, ← hRα, mulVec_mulVec, adjugateE7_mul, smul_mulVec, one_mulVec]
    exact smul_right_injective _ (by norm_num) this
  have hval : α ⬝ᵥ (rootE7.gram *ᵥ α) = 2 * (γ ⬝ᵥ (adjE7 *ᵥ γ)) := by
    rw [hRα, dotProduct_smul, hαγ, dotProduct_comm, smul_eq_mul]
  rw [hval] at h4
  rcases val7_cases γ with ⟨b, rfl, -⟩ | ⟨b, -, h3⟩
  · intro i
    rw [hαγ, mulVec_mulVec, adjugateE7_mul, smul_mulVec, one_mulVec]
    simp
  · exfalso
    obtain ⟨c, hc⟩ := h4
    omega

/-! ### Not in `I_k` -/

/-- If `wᵀ adj(R) w ≤ det R` forces `w = 0`, then no `I_k` represents `R`. -/
theorem not_represents_standard_of_val {k m : ℕ} (R : GramLattice (Fin m)) (i₀ : Fin m)
    (hval : ∀ w, w ⬝ᵥ (R.gram.adjugate *ᵥ w) ≤ R.gram.det → w = 0) :
    ¬ (standardLattice k).Represents R := by
  rintro ⟨X, hX⟩
  have hd : 0 < (Xᵀ * (standardLattice k).gram * X).det := by rw [hX]; exact R.gram_det_pos
  -- every row of `X` vanishes
  have hrow : ∀ a, pairV (standardLattice k) X (Pi.single a 1) = 0 := by
    intro a
    apply hval
    have h1 := schurD_nonneg (standardLattice k) X hd (Pi.single a 1)
    have h2 : (standardLattice k).quadraticForm (Pi.single a 1) = 1 := by
      simp [quadraticForm, bilinearForm, standardLattice, diagonalLattice]
    rw [schurD, h2, hX] at h1
    linarith
  have hX0 : X = 0 := by
    ext a j
    have := congrFun (hrow a) j
    rw [pairV_apply, standard_bilinearForm] at this
    simpa [Pi.single_apply] using this
  have hpos := R.quadraticForm_pos (v := Pi.single i₀ 1) (by simp)
  have hdiag : R.quadraticForm (Pi.single i₀ 1) = R.gram i₀ i₀ := by
    simp [quadraticForm, bilinearForm, mulVec, dotProduct, Pi.single_apply]
  have h0 := congrFun (congrFun hX i₀) i₀
  rw [hX0] at h0
  simp at h0
  omega

theorem not_represents_standard_E6 {k : ℕ} : ¬ (standardLattice k).Represents rootE6 := by
  refine not_represents_standard_of_val rootE6 0 fun w hw => ?_
  rw [adjugate_rootE6, rootE6_det] at hw
  apply val6_eq_zero
  rcases val6_cases w with ⟨b, -, hb⟩ | h4
  · have := rootE6_even b
    have h0 := adjugateE6_nonneg w
    obtain ⟨m, hm⟩ := this
    omega
  · have := adjugateE6_nonneg w
    omega

theorem not_represents_standard_E7 {k : ℕ} : ¬ (standardLattice k).Represents rootE7 := by
  refine not_represents_standard_of_val rootE7 0 fun w hw => ?_
  rw [adjugate_rootE7, rootE7_det] at hw
  apply val7_eq_zero
  rcases val7_cases w with ⟨b, -, hb⟩ | ⟨b, -, h3⟩
  · have := rootE7_even b
    have h0 := adjugateE7_nonneg w
    obtain ⟨m, hm⟩ := this
    omega
  · have := adjugateE7_nonneg w
    omega

end KimKimOh
