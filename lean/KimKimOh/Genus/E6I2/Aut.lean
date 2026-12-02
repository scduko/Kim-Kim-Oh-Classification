import KimKimOh.Genus.E6I2.Defs
import KimKimOh.Genus.I8A1.Genus
import Mathlib.Tactic.NormDet

/-!
# `|Aut(E₆)| ≤ 103680`

`E₆ ⊥ ⟨6⟩` is the sublattice `P61 ℤ⁷` of `E₇` (Cartan matrix `Classification.Sufficiency7.G7`)
spanned by the simple roots `0, …, 5` and `w = 2ω₇ = (2, 3, 4, 6, 5, 4, 3)`, of norm `6` and
orthogonal to them: `P61ᵀ G7 P61 = K61 = E₆ ⊥ ⟨6⟩` and `det P61 = 3`.

* **Sign** (`sign`): an automorphism `σ` of `E₆` preserves the radical of `E₆` modulo 3, which is
  spanned by `r₆ = (1, 0, 2, 0, 1, 2)` (`radical6`), so `σ r₆ ≡ ε r₆ (mod 3)` with `ε = ±1`
  (`sign_spec`).
* **Extension** (`extM`): with `τ = σ ⊥ ε` (`tau61`), `P61 τ P61⁻¹` is integral: the kernel of `P61`
  modulo 3 is spanned by `c = r₆ + e₆` (`P61_c`), the rows of `adj P61` are multiples of `e₆ᵀ`
  modulo 3 (`adjugate_rows`), and `τ c ≡ ε c` (`tau_c`).
* `ε P61 τ P61⁻¹` is an automorphism of `E₇` fixing `w` (`autN`, `nM_w`); with `ε` it determines `σ`
  (`emb_injective`).
* **Orbit**: the class of `w` modulo 3 has 56 images under the Weyl group (`orbit61`, a tree of
  simple reflections), so its stabilizer has at most `|Aut E₇| / 56 = 51840` elements
  (`card_stab_le`, with `I8A1.card_aut_G7`).

Hence `|Aut(E₆)| ≤ 2·51840 = 103680` (`card_aut_G6_le`), the true order. The orbit is recomputed in
`scripts/classification/oh6/e7_host.py`.
-/

open Matrix QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane.Mass
open QuadFormsKB.Tamagawa.Frames (blockMat blockMat_transpose blockMat_inj)

namespace KimKimOh.E6I2

open E7A1 (mem_aut_iff_gram)

/-! ### Automorphisms from Gram identities -/

/-- A matrix preserving a nondegenerate Gram matrix is invertible. -/
theorem isUnit_of_gram {n : ℕ} {G M : Matrix (Fin n) (Fin n) ℤ} (hG : G.det ≠ 0)
    (h : Mᵀ * G * M = G) : IsUnit M := by
  have e := congrArg det h
  rw [det_mul, det_mul, det_transpose] at e
  have h1 : M.det * M.det = 1 := by
    have h0 : (M.det * M.det - 1) * G.det = 0 := by linear_combination e
    rcases mul_eq_zero.mp h0 with h0 | h0
    · linear_combination h0
    · exact absurd h0 hG
  exact (isUnit_iff_isUnit_det M).mpr (IsUnit.of_mul_eq_one _ h1)

/-- The automorphism of `G` given by a matrix `M` with `Mᵀ G M = G`. -/
noncomputable def autOfGram {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.det ≠ 0) (hGt : Gᵀ = G)
    (M : Matrix (Fin n) (Fin n) ℤ) (h : Mᵀ * G * M = G) : Aut (ofMatrixZ G) :=
  ⟨(isUnit_of_gram hG h).unit, (mem_aut_iff_gram hGt _).mpr h⟩

theorem autOfGram_val {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.det ≠ 0) (hGt : Gᵀ = G)
    (M : Matrix (Fin n) (Fin n) ℤ) (h : Mᵀ * G * M = G) : (autOfGram hG hGt M h).1.val = M :=
  IsUnit.unit_spec _

theorem G7_transpose : Classification.Sufficiency7.G7ᵀ = Classification.Sufficiency7.G7 := by decide

theorem G7_det : Classification.Sufficiency7.G7.det = 2 := by
  rw [Classification.Sufficiency7.G7]; eval_det

/-! ### `E₆ ⊥ ⟨6⟩ ⊂ E₇` -/

/-- The simple roots `0, …, 5` and `w = (2, 3, 4, 6, 5, 4, 3)`. -/
def P61 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 2; 0, 1, 0, 0, 0, 0, 3; 0, 0, 1, 0, 0, 0, 4; 0, 0, 0, 1, 0, 0, 6;
    0, 0, 0, 0, 1, 0, 5; 0, 0, 0, 0, 0, 1, 4; 0, 0, 0, 0, 0, 0, 3]

/-- The adjugate of `P61`. -/
def adjugateP61 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 0, 0, 0, 0, 0, -2; 0, 3, 0, 0, 0, 0, -3; 0, 0, 3, 0, 0, 0, -4; 0, 0, 0, 3, 0, 0, -6;
    0, 0, 0, 0, 3, 0, -5; 0, 0, 0, 0, 0, 3, -4; 0, 0, 0, 0, 0, 0, 1]

theorem P61_adjugate : P61 * adjugateP61 = (3 : ℤ) • 1 := by decide

theorem adjugate_P61 : adjugateP61 * P61 = (3 : ℤ) • 1 := by decide

/-- `E₆ ⊥ ⟨6⟩`. -/
def K61 : Matrix (Fin 7) (Fin 7) ℤ := blockMat G6 0 0 !![6]

theorem K61_eq : P61ᵀ * Classification.Sufficiency7.G7 * P61 = K61 := by decide +kernel

/-- The radical of `E₆` modulo 3. -/
def r6 : Fin 6 → ℤ := ![1, 0, 2, 0, 1, 2]

/-- `c = r₆ + e₆`, spanning the kernel of `P61` modulo 3. -/
def c61 : Fin 7 → ℤ := ![1, 0, 2, 0, 1, 2, 1]

/-- The `⟨6⟩` vector. -/
def e6v : Fin 7 → ℤ := ![0, 0, 0, 0, 0, 0, 1]

/-- `w = 2ω₇`. -/
def w61 : Fin 7 → ℤ := ![2, 3, 4, 6, 5, 4, 3]

theorem P61_e6 : P61 *ᵥ e6v = w61 := by decide

theorem P61_c : ∀ i, 3 ∣ (P61 *ᵥ c61) i := by decide

/-- The rows of `adj P61` are multiples of `e₆ᵀ` modulo 3. -/
theorem adjugate_rows : ∀ i j, 3 ∣ adjugateP61 i j - c61 i * e6v j := by decide

theorem G6_r6 : ∀ i, 3 ∣ (G6 *ᵥ r6) i := by decide

set_option maxRecDepth 100000 in
/-- The radical of `E₆` modulo 3 is `{0, ±r₆}`. -/
theorem radical6 : ∀ u : Fin 6 → ZMod 3,
    (∀ i, ((G6 *ᵥ fun j => ((u j).val : ℤ)) i : ZMod 3) = 0) → u ≠ 0 →
    u = (fun i => ((r6 i : ℤ) : ZMod 3)) ∨ u = (fun i => ((-r6 i : ℤ) : ZMod 3)) := by
  decide +kernel

/-! ### The sign -/

section Sign

variable {σ : GL (Fin 6) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G6))
include hσ

/-- `G6 σ = σ⁻ᵀ G6`. -/
theorem G6_mul : G6 * σ.val = (σ⁻¹).valᵀ * G6 := by
  have h := (mem_aut_iff_gram G6_transpose σ).mp hσ
  calc G6 * σ.val = (σ.val * (σ⁻¹).val)ᵀ * G6 * σ.val := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one, Matrix.one_mul]
    _ = (σ⁻¹).valᵀ * (σ.valᵀ * G6 * σ.val) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (σ⁻¹).valᵀ * G6 := by rw [h]

/-- `σ r₆ ≡ ± r₆ (mod 3)`. -/
theorem radical_sign : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ i, 3 ∣ (σ.val *ᵥ r6) i - e * r6 i := by
  set u := σ.val *ᵥ r6
  have hrad : ∀ i, 3 ∣ (G6 *ᵥ u) i := by
    intro i
    rw [mulVec_mulVec, G6_mul hσ, ← mulVec_mulVec]
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (G6_r6 j) _
  set ub : Fin 6 → ZMod 3 := fun i => (u i : ZMod 3)
  have hl : ∀ i, 3 ∣ u i - ((ub i).val : ℤ) := by
    intro i
    have := ZMod.val_intCast (n := 3) (u i)
    simp only [ub]
    push_cast at this
    omega
  have hK : ∀ i, ((G6 *ᵥ fun j => ((ub j).val : ℤ)) i : ZMod 3) = 0 := by
    intro i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : (G6 *ᵥ fun j => ((ub j).val : ℤ)) i =
        (G6 *ᵥ u) i - (G6 *ᵥ (u - fun j => ((ub j).val : ℤ))) i := by
      rw [mulVec_sub]; simp
    rw [this]
    refine dvd_sub (hrad i) ?_
    simp only [mulVec, dotProduct, Pi.sub_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hl j) _
  have hub : ub ≠ 0 := by
    intro h0
    have hu0 : ∀ i, 3 ∣ u i := fun i => by
      have := congrFun h0 i
      simpa [ub, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
    have e : r6 = (σ⁻¹).val *ᵥ u := by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    have h3 : (3 : ℤ) ∣ r6 0 := by
      rw [e]
      simp only [mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hu0 j) _
    exact absurd h3 (by decide)
  rcases radical6 ub hK hub with h | h
  · refine ⟨1, Or.inl rfl, fun i => ?_⟩
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp (congrFun h i).symm
    simpa using this
  · refine ⟨-1, Or.inr rfl, fun i => ?_⟩
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp (congrFun h i).symm
    simpa using this

end Sign

open Classical in
/-- `ε = ±1` with `σ r₆ ≡ ε r₆ (mod 3)`. -/
noncomputable def sign (σ : GL (Fin 6) ℤ) : ℤ := if ∀ i, 3 ∣ (σ.val *ᵥ r6) i - r6 i then 1 else -1

theorem sign_cases (σ : GL (Fin 6) ℤ) : sign σ = 1 ∨ sign σ = -1 := by
  unfold sign; split_ifs <;> simp

theorem sign_sq (σ : GL (Fin 6) ℤ) : sign σ * sign σ = 1 := by
  rcases sign_cases σ with h | h <;> rw [h] <;> norm_num

theorem sign_spec {σ : GL (Fin 6) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G6)) :
    ∀ i, 3 ∣ (σ.val *ᵥ r6) i - sign σ * r6 i := by
  unfold sign
  split_ifs with h
  · simpa using h
  · obtain ⟨e, he, hdiv⟩ := radical_sign hσ
    rcases he with rfl | rfl
    · exact absurd (by simpa using hdiv) h
    · exact hdiv

/-! ### The extension -/

/-- `τ = σ ⊥ ε` on `E₆ ⊥ ⟨6⟩`. -/
noncomputable def tau61 (σ : GL (Fin 6) ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  blockMat σ.val 0 0 !![sign σ]

section Ext

variable {σ : GL (Fin 6) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G6))
include hσ

theorem tau_gram : (tau61 σ)ᵀ * K61 * tau61 σ = K61 := by
  have h := (mem_aut_iff_gram G6_transpose σ).mp hσ
  have h1 : (!![sign σ] : Matrix (Fin 1) (Fin 1) ℤ)ᵀ * !![6] * !![sign σ] = !![6] := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    linear_combination 6 * sign_sq σ
  show (blockMat σ.val 0 0 !![sign σ])ᵀ * blockMat G6 0 0 !![6] * blockMat σ.val 0 0 !![sign σ] =
    blockMat G6 0 0 !![6]
  rw [blockMat_transpose, transpose_zero, transpose_zero, blockMat_diag_mul,
      blockMat_diag_mul, h, h1]

theorem tau_c : ∀ i, 3 ∣ (tau61 σ *ᵥ c61) i - sign σ * c61 i := by
  have hr : (fun a => c61 (Fin.castAdd 1 a)) = r6 := by funext a; fin_cases a <;> rfl
  intro i
  refine Fin.addCases (m := 6) (n := 1) (fun a => ?_) (fun b => ?_) i
  · rw [tau61, blockMat_mulVec_castAdd, hr, show c61 (Fin.castAdd 1 a) = r6 a from congrFun hr a]
    exact sign_spec hσ a
  · rw [tau61, blockMat_mulVec_natAdd]
    fin_cases b
    simp [c61, mulVec, dotProduct]

/-- **`P61 τ adj(P61)` is divisible by 3.** -/
theorem ext_dvd (i j : Fin 7) : 3 ∣ (P61 * tau61 σ * adjugateP61) i j := by
  rw [Matrix.mul_apply]
  have e : ∑ l, (P61 * tau61 σ) i l * adjugateP61 l j = e6v j * (P61 *ᵥ (tau61 σ *ᵥ c61)) i +
      ∑ l, (P61 * tau61 σ) i l * (adjugateP61 l j - c61 l * e6v j) := by
    rw [mulVec_mulVec]
    simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  refine dvd_add (dvd_mul_of_dvd_right ?_ _)
    (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (adjugate_rows l j) _)
  have : P61 *ᵥ (tau61 σ *ᵥ c61) = sign σ • (P61 *ᵥ c61) +
      P61 *ᵥ (tau61 σ *ᵥ c61 - sign σ • c61) := by
    rw [mulVec_sub, mulVec_smul]; abel
  rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine dvd_add (dvd_mul_of_dvd_right (P61_c i) _) ?_
  simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (tau_c hσ l) _

end Ext

/-- `P61 τ P61⁻¹`, integral by `ext_dvd`. -/
noncomputable def extM (σ : GL (Fin 6) ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => (P61 * tau61 σ * adjugateP61) i j / 3

theorem cancel_P61_left {X Y : Matrix (Fin 7) (Fin 7) ℤ} (h : P61 * X = P61 * Y) : X = Y := by
  have := congrArg (adjugateP61 * ·) h
  simp only [← Matrix.mul_assoc, adjugate_P61, Matrix.smul_mul, Matrix.one_mul] at this
  exact smul_right_injective _ (by norm_num : (3 : ℤ) ≠ 0) this

section ExtM

variable {σ : GL (Fin 6) ℤ} (hσ : σ ∈ Aut (ofMatrixZ G6))
include hσ

theorem three_extM : (3 : ℤ) • extM σ = P61 * tau61 σ * adjugateP61 := by
  ext i j; simp [extM, Int.mul_ediv_cancel' (ext_dvd hσ i j)]

theorem extM_P61 : extM σ * P61 = P61 * tau61 σ := by
  apply smul_right_injective _ (by norm_num : (3 : ℤ) ≠ 0)
  show (3 : ℤ) • (extM σ * P61) = (3 : ℤ) • (P61 * tau61 σ)
  rw [← Matrix.smul_mul, three_extM hσ, Matrix.mul_assoc, adjugate_P61, Matrix.mul_smul,
      Matrix.mul_one]

theorem extM_gram : (extM σ)ᵀ * Classification.Sufficiency7.G7 * extM σ =
    Classification.Sufficiency7.G7 := by
  have h1 : P61ᵀ * ((extM σ)ᵀ * Classification.Sufficiency7.G7 * extM σ) * P61 =
      P61ᵀ * Classification.Sufficiency7.G7 * P61 := by
    calc P61ᵀ * ((extM σ)ᵀ * Classification.Sufficiency7.G7 * extM σ) * P61 =
        (extM σ * P61)ᵀ * Classification.Sufficiency7.G7 * (extM σ * P61) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (tau61 σ)ᵀ * (P61ᵀ * Classification.Sufficiency7.G7 * P61) * tau61 σ := by
          rw [extM_P61 hσ, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P61ᵀ * Classification.Sufficiency7.G7 * P61 := by rw [K61_eq, tau_gram hσ]
  have h2 : adjugateP61ᵀ * (P61ᵀ * ((extM σ)ᵀ * Classification.Sufficiency7.G7 * extM σ) *
      P61) * adjugateP61 =
      adjugateP61ᵀ * (P61ᵀ * Classification.Sufficiency7.G7 * P61) * adjugateP61 := by rw [h1]
  have e : ∀ M : Matrix (Fin 7) (Fin 7) ℤ,
      adjugateP61ᵀ * (P61ᵀ * M * P61) * adjugateP61 = (9 : ℤ) • M := by
    intro M
    calc adjugateP61ᵀ * (P61ᵀ * M * P61) * adjugateP61 =
        (P61 * adjugateP61)ᵀ * M * (P61 * adjugateP61) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (9 : ℤ) • M := by
          rw [P61_adjugate, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_smul,
            Matrix.mul_one, smul_smul]; norm_num
  rw [e, e] at h2
  exact smul_right_injective _ (by norm_num : (9 : ℤ) ≠ 0) h2

omit hσ in
theorem tau_e6 : tau61 σ *ᵥ e6v = sign σ • e6v := by
  have h0 : (fun a => e6v (Fin.castAdd 1 a)) = 0 := by funext a; fin_cases a <;> rfl
  ext i
  refine Fin.addCases (m := 6) (n := 1) (fun a => ?_) (fun b => ?_) i
  · rw [tau61, blockMat_mulVec_castAdd, h0, mulVec_zero, Pi.smul_apply,
      show e6v (Fin.castAdd 1 a) = 0 from congrFun h0 a]
    simp
  · rw [tau61, blockMat_mulVec_natAdd]
    fin_cases b
    simp [e6v, mulVec, dotProduct]

/-- `ε P61 τ P61⁻¹`. -/
noncomputable def nM (σ : GL (Fin 6) ℤ) : Matrix (Fin 7) (Fin 7) ℤ := sign σ • extM σ

theorem nM_gram : (nM σ)ᵀ * Classification.Sufficiency7.G7 * nM σ =
    Classification.Sufficiency7.G7 := by
  simp only [nM, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_sq,
      one_smul, extM_gram hσ]

/-- **`ε P61 τ P61⁻¹` fixes `w`.** -/
theorem nM_w : nM σ *ᵥ w61 = w61 := by
  rw [nM, smul_mulVec, ← P61_e6, mulVec_mulVec, extM_P61 hσ, ← mulVec_mulVec, tau_e6, mulVec_smul,
    smul_smul, sign_sq, one_smul]

end ExtM

/-- The automorphism `ε P61 τ P61⁻¹` of `E₇`. -/
noncomputable def autN (σ : Aut (ofMatrixZ G6)) : Aut (ofMatrixZ Classification.Sufficiency7.G7) :=
  autOfGram (by rw [G7_det]; norm_num) G7_transpose (nM σ.1) (nM_gram σ.2)

/-! ### The stabilizer of the class of `w` -/

/-- `Aut(E₇)` acts on `E₇ / 3E₇`. -/
instance : MulAction (Aut (ofMatrixZ Classification.Sufficiency7.G7)) (Fin 7 → ZMod 3) where
  smul g u := (g.1.val.map (Int.castRingHom (ZMod 3))) *ᵥ u
  one_smul u := by
    show ((1 : GL (Fin 7) ℤ).val.map (Int.castRingHom (ZMod 3))) *ᵥ u = u
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul g h u := by
    show ((g * h).1.val.map (Int.castRingHom (ZMod 3))) *ᵥ u =
      (g.1.val.map (Int.castRingHom (ZMod 3))) *ᵥ ((h.1.val.map (Int.castRingHom (ZMod 3))) *ᵥ u)
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.map_mul, mulVec_mulVec]

/-- The class of `w`. -/
def wbar : Fin 7 → ZMod 3 := fun i => (w61 i : ZMod 3)

theorem cast_mulVec3 (M : Matrix (Fin 7) (Fin 7) ℤ) (v : Fin 7 → ℤ) :
    (M.map (Int.castRingHom (ZMod 3))) *ᵥ (fun i => (v i : ZMod 3)) =
    fun i => ((M *ᵥ v) i : ZMod 3) := by
  ext i; simp [mulVec, dotProduct]

/-- **`autN σ` fixes the class of `w`.** -/
theorem autN_fix (σ : Aut (ofMatrixZ G6)) : autN σ • wbar = wbar := by
  show ((autN σ).1.val.map (Int.castRingHom (ZMod 3))) *ᵥ (fun i => (w61 i : ZMod 3)) = wbar
  rw [autN, autOfGram_val, cast_mulVec3, nM_w σ.2]
  rfl

/-- `σ ↦ (autN σ, ε = 1)`. -/
noncomputable def emb (σ : Aut (ofMatrixZ G6)) :
    MulAction.stabilizer (Aut (ofMatrixZ Classification.Sufficiency7.G7)) wbar × Bool :=
  (⟨autN σ, autN_fix σ⟩, decide (sign σ.1 = 1))

theorem emb_injective : Function.Injective emb := by
  intro σ τ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hN : nM σ.1 = nM τ.1 := by
    have := congrArg (fun g : MulAction.stabilizer (Aut (ofMatrixZ Classification.Sufficiency7.G7))
        wbar => g.1.1.val) h1
    simpa only [autN, autOfGram_val] using this
  have hs : sign σ.1 = sign τ.1 := by
    rcases sign_cases σ.1 with h3 | h3 <;> rcases sign_cases τ.1 with h4 | h4 <;> simp_all
  have hE : extM σ.1 = extM τ.1 := by
    have := congrArg (fun M => sign σ.1 • M) hN
    simp only [nM, smul_smul, hs, sign_sq, one_smul] at this
    exact this
  have hP : P61 * tau61 σ.1 = P61 * tau61 τ.1 := by rw [← extM_P61 σ.2, ← extM_P61 τ.2, hE]
  obtain ⟨e1, -⟩ := blockMat_inj (cancel_P61_left hP)
  exact Subtype.ext (Units.ext e1)

/-! ### The orbit of the class of `w` -/

/-- The simple reflection `sᵢ x = x − (G7 x)ᵢ eᵢ`. -/
def sM7 (i : Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) -
      (if a = i then Classification.Sufficiency7.G7 i b else 0)

theorem sM7_sq : ∀ i, sM7 i * sM7 i = 1 := by decide +kernel

theorem sM7_gram : ∀ i, (sM7 i)ᵀ * Classification.Sufficiency7.G7 * sM7 i =
    Classification.Sufficiency7.G7 := by decide +kernel

/-- The simple reflection as an automorphism of `E₇`. -/
def sAut7 (i : Fin 7) : Aut (ofMatrixZ Classification.Sufficiency7.G7) :=
  ⟨⟨sM7 i, sM7 i, sM7_sq i, sM7_sq i⟩, (mem_aut_iff_gram G7_transpose _).mpr (sM7_gram i)⟩

/-- The vector modulo 3 with code `n = ∑ uᵢ 3ⁱ`. -/
def codeVector3 (n : ℕ) : Fin 7 → ZMod 3 := fun i => ((n / 3 ^ i.val % 3 : ℕ) : ZMod 3)

/-- The orbit of the class of `w`, as codes, with the BFS parents and reflections. -/
def orbit61 : List ℕ :=
  [416, 1145, 1388, 1226, 1253, 1256, 1262, 1265, 1260, 1263, 1292, 1290, 1373,
  1272, 1371, 887, 1353, 885, 1616, 1299, 867, 1614, 1302, 813, 1596, 816, 894, 1542,
  897, 1545, 1623,
  924, 1626, 1866, 933, 1653, 1869, 934, 1662, 1896, 1663, 1905, 1734, 1906, 1743, 1744, 1770, 1771,
  1764, 1765, 1780, 1774, 1720, 1801, 2044, 586]
def par61 : List ℕ :=
  [0, 0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 9, 10, 11, 11, 12, 13, 14, 15, 16, 16, 17, 19,
  19, 20, 22, 23, 23, 25, 25, 26, 28, 28, 30, 31, 31, 32, 34, 34, 35, 37, 38, 39, 40, 41,
  43, 44, 45, 46,
  47, 47, 49, 51, 52, 53, 54]
def refl61 : List ℕ :=
  [0, 6, 5, 4, 3, 1, 2, 2, 0, 0, 3, 3, 4, 2, 4, 5, 4, 5, 6, 3, 5, 6, 1, 5, 6, 5, 4,
  6, 4, 6, 6, 3, 6, 5, 2, 6, 5, 0, 6, 5, 6, 5, 4, 5, 4, 4, 3, 3, 1, 1, 2, 2, 3, 4, 5, 6]

set_option maxRecDepth 100000 in
theorem orbit61_tree : codeVector3 (orbit61.getD 0 0) = wbar ∧ ∀ k < 56, 0 < k →
    par61.getD k 0 < k ∧ ((sM7 ⟨refl61.getD k 0 % 7, Nat.mod_lt _ (by norm_num)⟩).map
      (Int.castRingHom (ZMod 3))) *ᵥ codeVector3 (orbit61.getD (par61.getD k 0) 0) =
      codeVector3 (orbit61.getD k 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orbit61_nodup : ((List.range 56).map fun k => codeVector3 (orbit61.getD k 0)).Nodup := by
  decide +kernel

theorem orbit61_mem : ∀ k < 56,
    codeVector3 (orbit61.getD k 0) ∈ MulAction.orbit
    (Aut (ofMatrixZ Classification.Sufficiency7.G7)) wbar := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [orbit61_tree.1]; exact MulAction.mem_orbit_self _
  · obtain ⟨hp, he⟩ := orbit61_tree.2 k hk hpos
    obtain ⟨g, hg⟩ := ih _ hp (by omega)
    refine ⟨sAut7 ⟨refl61.getD k 0 % 7, Nat.mod_lt _ (by norm_num)⟩ * g, ?_⟩
    change g • wbar = _ at hg
    change (sAut7 ⟨refl61.getD k 0 % 7, Nat.mod_lt _ (by norm_num)⟩ * g) • wbar = _
    rw [mul_smul, hg, ← he]
    rfl

/-- **The stabilizer of the class of `w` has at most `|Aut E₇| / 56` elements.** -/
theorem card_stab_le : Nat.card (MulAction.stabilizer
    (Aut (ofMatrixZ Classification.Sufficiency7.G7)) wbar) ≤ 51840 := by
  classical
  have hfin : Finite (Aut (ofMatrixZ Classification.Sufficiency7.G7)) := I8A1.finite_aut_G7
  let _ : Fintype (Aut (ofMatrixZ Classification.Sufficiency7.G7)) := Fintype.ofFinite _
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (Aut (ofMatrixZ Classification.Sufficiency7.G7)) wbar
  simp only [Fintype.card_eq_nat_card] at hos
  rw [I8A1.card_aut_G7] at hos
  have horb : 56 ≤ Nat.card (MulAction.orbit
      (Aut (ofMatrixZ Classification.Sufficiency7.G7)) wbar) := by
    set F := ((List.range 56).map fun k => codeVector3 (orbit61.getD k 0)).toFinset
    have hsub : (F : Set (Fin 7 → ZMod 3)) ⊆
        MulAction.orbit (Aut (ofMatrixZ Classification.Sufficiency7.G7)) wbar := by
      intro x hx
      simp only [F, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact orbit61_mem k hk
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup orbit61_nodup, List.length_map,
      List.length_range] at h1
    rwa [Nat.card_coe_set_eq]
  nlinarith

/-- **`|Aut(E₆)| ≤ 103680`.** -/
theorem card_aut_G6_le : Nat.card (Aut (ofMatrixZ G6)) ≤ 103680 := by
  have hfin : Finite (Aut (ofMatrixZ Classification.Sufficiency7.G7)) := I8A1.finite_aut_G7
  have h := Nat.card_le_card_of_injective emb emb_injective
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  have := card_stab_le
  omega

end KimKimOh.E6I2
