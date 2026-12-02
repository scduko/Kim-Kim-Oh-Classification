import KimKimOh.Classification.Candidates2.Step33
import Mathlib.Data.Nat.Prime.Int

/-!
# Lattices containing `A₂` (KKO §3, subcase 2)

Let `M` represent `A₂`, with no vector of norm 1. By `exists_glue`, `M ⊇ A₂ ⊥ N` with
`3 M ⊆ A₂ ⊥ N`.

* `a2_saturated`: if `3 y = X a` for the copy `X` of `A₂`, then `3 ∣ a`: `A₂` has no proper
  integral overlattice.
* `struct_A2`: `M ≅ A₂` (rank 2), or `M ≅ A₂ ⊥ ⟨q⟩` or `M ≅ [2,1,2,1,γ]` with `q, γ ≥ 2`
  (rank 3), or `M` has rank at least 4.
-/

namespace KimKimOh

open Matrix GramLattice

theorem bilinearForm_mulVec {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (L : GramLattice ι)
    (X : Matrix ι κ ℤ) (Y : Matrix ι μ ℤ) (a : κ → ℤ) (b : μ → ℤ) :
    L.bilinearForm (X *ᵥ a) (Y *ᵥ b) = a ⬝ᵥ ((Xᵀ * L.gram * Y) *ᵥ b) := by
  simp only [bilinearForm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem rootA2_gram : rootA2.gram = !![2, -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `A₂` has no proper integral overlattice: if `3 y = X a` for a copy `X` of `A₂`, then
`3 ∣ a`. -/
theorem a2_saturated {ι : Type*} [Fintype ι] (M : GramLattice ι) (X : Matrix ι (Fin 2) ℤ)
    (hX : Xᵀ * M.gram * X = rootA2.gram) (y : ι → ℤ) (a : Fin 2 → ℤ)
    (h : (3 : ℤ) • y = X *ᵥ a) : 3 ∣ a 0 ∧ 3 ∣ a 1 := by
  -- the pairings with the roots
  set u := (Xᵀ * M.gram) *ᵥ y
  have hu : (3 : ℤ) • u = rootA2.gram *ᵥ a := by
    simp only [u, ← mulVec_smul, h, mulVec_mulVec, hX]
  rw [rootA2_gram] at hu
  have hu0 := congrFun hu 0
  have hu1 := congrFun hu 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at hu0 hu1
  -- the norm
  have hq : 9 * M.quadraticForm y = 2 * a 0 ^ 2 - 2 * a 0 * a 1 + 2 * a 1 ^ 2 := by
    have e1 : M.quadraticForm ((3 : ℤ) • y) = 9 * M.quadraticForm y := by
      rw [quadraticForm_smul]; ring
    have e2 : M.quadraticForm (X *ᵥ a) = 2 * a 0 ^ 2 - 2 * a 0 * a 1 + 2 * a 1 ^ 2 := by
      rw [quadraticForm, bilinearForm_mulVec, hX, rootA2_gram]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [← e1, h, e2]
  have ha1 : a 1 = 2 * a 0 - 3 * u 0 := by linarith
  have key : 9 * M.quadraticForm y = 6 * a 0 ^ 2 - 18 * (a 0 * u 0) + 18 * u 0 ^ 2 := by
    rw [hq, ha1]
    ring
  have h3 : (3 : ℤ) ∣ a 0 ^ 2 := by omega
  have h0 : (3 : ℤ) ∣ a 0 := Prime.dvd_of_dvd_pow Int.prime_three h3
  exact ⟨h0, by rw [ha1]; exact dvd_sub (dvd_mul_of_dvd_right h0 2) (dvd_mul_right 3 _)⟩

/-- **Lattices containing `A₂` without norm 1.** -/
theorem struct_A2 {m₀ : ℕ} (M : GramLattice (Fin m₀)) (hno1 : ∀ y, M.quadraticForm y ≠ 1)
    (hA : M.Represents rootA2) :
    (m₀ = 2 ∧ M.Isometric rootA2) ∨
    (m₀ = 3 ∧ ((∃ N : GramLattice (Fin 1), 2 ≤ N.gram 0 0 ∧ M.Isometric (rootA2.orthogonalSum N)) ∨
      (∃ (P : GramLattice (Fin 3)) (γ : ℤ), 2 ≤ γ ∧ P.gram = !![2, 1, 0; 1, 2, 1; 0, 1, γ] ∧
        M.Isometric P))) ∨
    4 ≤ m₀ := by
  obtain ⟨m, N, W, hW, hcard, ⟨Z, hWZ⟩, hperp⟩ := M.exists_glue rootA2 hA
  have hdet : rootA2.gram.det = 3 := by rw [rootA2_gram]; simp [det_fin_two]
  rw [hdet] at hWZ
  simp only [Fintype.card_fin] at hcard
  -- the copy of `A₂` and the decomposition `3 y = W (Z y)`
  set X : Matrix (Fin m₀) (Fin 2) ℤ := Matrix.of fun a j => W a (Sum.inl j) with hXdef
  have hX : Xᵀ * M.gram * X = rootA2.gram := by
    ext i j
    have := congrFun (congrFun hW (Sum.inl i)) (Sum.inl j)
    rw [transpose_mul_mul_apply] at this ⊢
    simpa [X] using this
  have hdec : ∀ y : Fin m₀ → ℤ, (3 : ℤ) • y = W *ᵥ (Z *ᵥ y) := fun y => by
    rw [mulVec_mulVec, hWZ, smul_mulVec, one_mulVec]
  have hWinj := M.injective_of_gram (rootA2.orthogonalSum N) hW
  have hZW : Z * W = (3 : ℤ) • (1 : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ) := by
    ext k k'
    have hcol :=
        hWinj (fun l => (Z * W - (3 : ℤ) • 1 : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ) l k') (by
      have : W * (Z * W - (3 : ℤ) • 1) = 0 := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hWZ, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_one, sub_self]
      funext l
      have := congrFun (congrFun this l) k'
      simpa [Matrix.mul_apply, mulVec, dotProduct] using this)
    have := congrFun hcol k
    simp only [Matrix.sub_apply, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  -- the `A₂`-part of `W z`
  have hWsplit : ∀ z : Fin 2 ⊕ Fin m → ℤ,
      W *ᵥ z = X *ᵥ (z ∘ Sum.inl) + W *ᵥ Sum.elim 0 (z ∘ Sum.inr) := by
    intro z
    funext l
    simp [X, mulVec, dotProduct, Fintype.sum_sum_type]
  rcases Nat.lt_or_ge m 2 with hm | hm
  rotate_left
  · exact Or.inr (Or.inr (by omega))
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm01 with rfl | rfl
  · -- rank 2: `M ≅ A₂`
    left
    refine ⟨by omega, isometric_of_span M rootA2 X hX fun y => ?_⟩
    have h3 := hdec y
    rw [hWsplit] at h3
    have hz : W *ᵥ Sum.elim 0 ((Z *ᵥ y) ∘ Sum.inr) = 0 := by
      funext l
      simp [mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hz, add_zero] at h3
    obtain ⟨h0, h1⟩ := a2_saturated M X hX y _ h3
    refine ⟨fun j => (Z *ᵥ y) (Sum.inl j) / 3, ?_⟩
    have : (3 : ℤ) • y = (3 : ℤ) • (X *ᵥ fun j => (Z *ᵥ y) (Sum.inl j) / 3) := by
      rw [h3, ← mulVec_smul]
      congr 1
      funext j
      fin_cases j
      · exact (Int.mul_ediv_cancel' h0).symm
      · exact (Int.mul_ediv_cancel' h1).symm
    exact smul_right_injective _ (by norm_num) this
  · -- rank 3
    right
    left
    refine ⟨by omega, ?_⟩
    set f : Fin m₀ → ℤ := fun l => W l (Sum.inr 0) with hfdef
    set c : (Fin m₀ → ℤ) → ℤ := fun y => (Z *ᵥ y) (Sum.inr 0) with hcdef
    set a : (Fin m₀ → ℤ) → Fin 2 → ℤ := fun y j => (Z *ᵥ y) (Sum.inl j) with hadef
    have hfW : f = W *ᵥ Pi.single (Sum.inr 0) 1 := by
      funext l
      simp [f, mulVec, dotProduct, Pi.single_apply]
    have hdec' : ∀ y, (3 : ℤ) • y = X *ᵥ a y + c y • f := by
      intro y
      rw [hdec y, hWsplit]
      congr 1
      funext l
      simp [f, c, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    have hc_lin : ∀ y y' (s s' : ℤ), c (s • y + s' • y') = s * c y + s' * c y' := by
      intro y y' s s'
      show (Z *ᵥ (s • y + s' • y')) _ = _
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      rfl
    have hZf : Z *ᵥ f = (3 : ℤ) • Pi.single (Sum.inr 0) 1 := by
      rw [hfW, mulVec_mulVec, hZW, smul_mulVec, one_mulVec]
    have hcf : c f = 3 := by
      simp only [c]
      rw [hZf]
      simp
    have hcX : ∀ v : Fin 2 → ℤ, c (X *ᵥ v) = 0 := by
      intro v
      have : X *ᵥ v = W *ᵥ Sum.elim v 0 := by
        funext l
        simp [X, mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [c, this, mulVec_mulVec, hZW, smul_mulVec, one_mulVec, Pi.smul_apply,
        Sum.elim_inr, Pi.zero_apply, smul_zero]
    have hNq : N.gram 0 0 = M.quadraticForm f := by
      have := congrFun (congrFun hW (Sum.inr 0)) (Sum.inr 0)
      rw [transpose_mul_mul_apply] at this
      simpa [f, quadraticForm] using this.symm
    have hf0 : f ≠ 0 := by
      intro h0
      have := hcf
      rw [h0] at this
      simp [c] at this
    by_cases hall : ∀ y, 3 ∣ c y
    · -- `M ≅ A₂ ⊥ ⟨q⟩`
      left
      refine ⟨N, ?_, isometric_of_span M (rootA2.orthogonalSum N) W hW fun y => ?_⟩
      · rw [hNq]
        have := M.quadraticForm_pos hf0
        have := hno1 f
        omega
      obtain ⟨k, hk⟩ := hall y
      have h3 : (3 : ℤ) • (y - k • f) = X *ᵥ a y := by
        rw [smul_sub, hdec' y, hk, smul_comm, ← smul_assoc]
        simp [mul_comm]
      obtain ⟨h0, h1⟩ := a2_saturated M X hX _ _ h3
      refine ⟨Sum.elim (fun j => a y j / 3) (fun _ => k), ?_⟩
      have e : y - k • f = X *ᵥ fun j => a y j / 3 := by
        have : (3 : ℤ) • (y - k • f) = (3 : ℤ) • (X *ᵥ fun j => a y j / 3) := by
          rw [h3, ← mulVec_smul]
          congr 1
          funext j
          fin_cases j
          · exact (Int.mul_ediv_cancel' h0).symm
          · exact (Int.mul_ediv_cancel' h1).symm
        exact smul_right_injective _ (by norm_num) this
      have hz : W *ᵥ (Sum.elim (fun j => a y j / 3) (fun _ : Fin 1 => k)) =
          (X *ᵥ fun j => a y j / 3) + k • f := by
        funext l
        simp [X, f, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
      rw [hz, ← e]
      simp
    · -- `M ≅ [2, 1, 2, 1, γ]`
      right
      push Not at hall
      obtain ⟨y₀, hy₀⟩ := hall
      -- a vector with `c = 1`
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, c y₁ = 1 := by
        have hmod : c y₀ % 3 = 1 ∨ c y₀ % 3 = 2 := by omega
        rcases hmod with h | h
        · refine ⟨(1 : ℤ) • y₀ + ((1 - c y₀) / 3) • f, ?_⟩
          rw [hc_lin, hcf]
          have : 3 ∣ 1 - c y₀ := by omega
          have := Int.ediv_mul_cancel this
          linarith
        · refine ⟨(-1 : ℤ) • y₀ + ((1 + c y₀) / 3) • f, ?_⟩
          rw [hc_lin, hcf]
          have : 3 ∣ 1 + c y₀ := by omega
          have := Int.ediv_mul_cancel this
          linarith
      -- every vector is `X a + c y · y₁`
      have hspan₁ : ∀ y, ∃ v : Fin 2 → ℤ, y = X *ᵥ v + c y • y₁ := by
        intro y
        set w := y - c y • y₁
        have hcw : c w = 0 := by
          have := hc_lin y y₁ 1 (-c y)
          simp only [one_smul, neg_smul, one_mul, hy₁, mul_one] at this
          simp only [w, sub_eq_add_neg]
          rw [this]
          ring
        have h3 := hdec' w
        rw [hcw, zero_smul, add_zero] at h3
        obtain ⟨h0, h1⟩ := a2_saturated M X hX _ _ h3
        refine ⟨fun j => a w j / 3, ?_⟩
        have e : w = X *ᵥ fun j => a w j / 3 := by
          have : (3 : ℤ) • w = (3 : ℤ) • (X *ᵥ fun j => a w j / 3) := by
            rw [h3, ← mulVec_smul]
            congr 1
            funext j
            fin_cases j
            · exact (Int.mul_ediv_cancel' h0).symm
            · exact (Int.mul_ediv_cancel' h1).symm
          exact smul_right_injective _ (by norm_num) this
        rw [← e]
        simp [w]
      -- the pairings of `y₁` with the roots
      set r₁ : Fin m₀ → ℤ := fun l => X l 0
      set r₂ : Fin m₀ → ℤ := fun l => X l 1
      have hXr : ∀ v : Fin 2 → ℤ, X *ᵥ v = v 0 • r₁ + v 1 • r₂ := by
        intro v
        funext l
        simp [r₁, r₂, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      have hgr : ∀ i j, M.bilinearForm (fun l => X l i) (fun l => X l j) =
          rootA2.gram i j := fun i j => by
        rw [← hX, transpose_mul_mul_apply]
      have h11 : M.bilinearForm r₁ r₁ = 2 := by rw [hgr, rootA2_gram]; rfl
      have h12 : M.bilinearForm r₁ r₂ = -1 := by rw [hgr, rootA2_gram]; rfl
      have h22 : M.bilinearForm r₂ r₂ = 2 := by rw [hgr, rootA2_gram]; rfl
      have h21 : M.bilinearForm r₂ r₁ = -1 := by rw [bilinearForm_comm, h12]
      set α₀ := M.bilinearForm r₁ y₁
      set α₁ := M.bilinearForm r₂ y₁
      -- `α ∉ T ℤ²`
      have hχ : ¬ (3 : ℤ) ∣ α₀ - α₁ := by
        intro hd
        set u₀ := (2 * α₀ + α₁) / 3
        set u₁ := (α₀ + 2 * α₁) / 3
        have hu₀ : 3 * u₀ = 2 * α₀ + α₁ := Int.mul_ediv_cancel' (by omega)
        have hu₁ : 3 * u₁ = α₀ + 2 * α₁ := Int.mul_ediv_cancel' (by omega)
        set w := y₁ - (u₀ • r₁ + u₁ • r₂)
        have hw : ∀ i, M.bilinearForm (fun l => W l (Sum.inl i)) w = 0 := by
          intro i
          fin_cases i
          · show M.bilinearForm r₁ w = 0
            simp only [w, bilinearForm_sub_right, bilinearForm_add_right,
                bilinearForm_smul_right, h11, h12]
            linarith
          · show M.bilinearForm r₂ w = 0
            simp only [w, bilinearForm_sub_right, bilinearForm_add_right,
                bilinearForm_smul_right, h21, h22]
            linarith
        obtain ⟨k, hk⟩ := hperp w hw
        have hcw : c w = 1 := by
          have := hc_lin y₁ (X *ᵥ ![u₀, u₁]) 1 (-1)
          simp only [one_smul, neg_smul, one_mul, hy₁, hcX, mul_zero, add_zero] at this
          rw [← this]
          congr 1
          simp only [w, hXr]
          simp [sub_eq_add_neg]
        have hck : c w = 3 * k 0 := by
          rw [hk]
          have : W *ᵥ Sum.elim 0 k = k 0 • f := by
            funext l
            simp [f, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
          rw [this, show k 0 • f = k 0 • f + (0 : ℤ) • f by simp, hc_lin, hcf]
          ring
        omega
      -- normalize `α` to `(1, 0)`
      set ε : ℤ := if (α₀ - α₁) % 3 = 1 then 1 else -1
      have hε : (α₀ - α₁ - ε) % 3 = 0 := by
        simp only [ε]
        split_ifs with h <;> omega
      have hε2 : ε * ε = 1 := by simp only [ε]; split_ifs <;> norm_num
      set u₀ := (2 * (α₀ - ε) + α₁) / 3
      set u₁ := ((α₀ - ε) + 2 * α₁) / 3
      have hu₀ : 3 * u₀ = 2 * (α₀ - ε) + α₁ := Int.mul_ediv_cancel' (by omega)
      have hu₁ : 3 * u₁ = (α₀ - ε) + 2 * α₁ := Int.mul_ediv_cancel' (by omega)
      set y₃ := ε • (y₁ - (u₀ • r₁ + u₁ • r₂))
      have hb1 : M.bilinearForm r₁ y₃ = 1 := by
        simp only [y₃, bilinearForm_smul_right, bilinearForm_sub_right,
            bilinearForm_add_right, h11, h12]
        have : α₀ - (u₀ * 2 + u₁ * -1) = ε := by linarith
        rw [this, hε2]
      have hb2 : M.bilinearForm r₂ y₃ = 0 := by
        simp only [y₃, bilinearForm_smul_right, bilinearForm_sub_right,
            bilinearForm_add_right, h21, h22]
        have : α₁ - (u₀ * -1 + u₁ * 2) = 0 := by linarith
        rw [this, mul_zero]
      -- the basis `r₂, -r₁, -y₃`
      let W₃ : Matrix (Fin m₀) (Fin 3) ℤ := Matrix.of fun l k => ![r₂ l, -r₁ l, -y₃ l] k
      have hcols : ∀ k, (fun l => W₃ l k) = ![r₂, -r₁, -y₃] k := fun k => by
        funext l
        fin_cases k <;> rfl
      have hG3 : W₃ᵀ * M.gram * W₃ = !![2, 1, 0; 1, 2, 1; 0, 1, M.quadraticForm y₃] := by
        ext i j
        rw [transpose_mul_mul_apply, hcols, hcols]
        fin_cases i <;> fin_cases j <;>
          simp [bilinearForm_neg_left, bilinearForm_comm M y₃ r₁, bilinearForm_comm M y₃ r₂, h11,
            h12, h21, h22,
            hb1, hb2, quadraticForm, bilinearForm_neg_right]
      have hdet3 : (W₃ᵀ * M.gram * W₃).det ≠ 0 := by
        rw [hG3, det_fin_three]
        simp
        have hy3 : y₃ ≠ 0 := by
          intro h0
          rw [h0, bilinearForm_zero_right] at hb1
          exact absurd hb1 (by norm_num)
        have := M.quadraticForm_pos hy3
        omega
      let P := M.ofPullback W₃ (M.injective_of_det hdet3)
      refine ⟨P, M.quadraticForm y₃, ?_, hG3, isometric_of_span M P W₃ rfl fun y => ?_⟩
      · have hy3 : y₃ ≠ 0 := by
          intro h0
          rw [h0, bilinearForm_zero_right] at hb1
          exact absurd hb1 (by norm_num)
        have := M.quadraticForm_pos hy3
        have := hno1 y₃
        omega
      · obtain ⟨v, hv⟩ := hspan₁ y
        have hy₁ : y₁ = ε • y₃ + (u₀ • r₁ + u₁ • r₂) := by
          simp only [y₃, smul_smul, hε2, one_smul]
          abel
        generalize c y = cy at hv
        refine ⟨![v 1 + cy * u₁, -(v 0 + cy * u₀), -(cy * ε)], ?_⟩
        rw [hv, hy₁, hXr]
        funext l
        simp [W₃, mulVec, dotProduct, Fin.sum_univ_three]
        ring

end KimKimOh
