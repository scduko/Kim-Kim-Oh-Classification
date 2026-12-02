import KimKimOh.Genus.Kko112Genus
import QuadFormsKB.Literature.Cassels.Ch14.LocalClassesTwo
import Mathlib.Tactic.NormNum.LegendreSymbol
import QuadFormsKB.Binary.GenusLocal

/-!
# Common lemmas for class number 1 computations

* `matrix_sq`: the matrix of the dyadic block `2ᵉ u x²` as an integer matrix.
* `posDefGram_of_real`: Hanke's `PosDefGram` from positive definiteness over `ℝ`.
* `zpEquiv_diagonal_two`: `diag(2^eᵢ uᵢ) ≅ diag(2^eᵢ uᵢ')` over `ℤ₂` when `uᵢ ≡ uᵢ' (mod 8)` are odd
  (`1 + 8k` is a square in `ℤ₂`).
-/

open Matrix

namespace KimKimOh.Genera

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass

theorem matrix_sq (e : ℕ) (u : ℤ) :
    (Cassels.DyBlock.sq e u).mat = (!![2 ^ e * u] : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast := by
  show (!![(2 : ℚ_[2]) ^ (e : ℤ) * (u : ℚ_[2])] : Matrix (Fin 1) (Fin 1) ℚ_[2]) = _
  ext i j; fin_cases i; fin_cases j; simp

/-- `PosDefGram` from positive definiteness over `ℝ`. -/
theorem posDefGram_of_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hs : Aᵀ = A)
    (h : (A.map (Int.cast : ℤ → ℝ)).PosDef) : PosDefGram A := by
  refine ⟨hs, fun x hx => ?_⟩
  have hx' : (fun i => (x i : ℝ)) ≠ 0 := fun h0 => hx (funext fun i => by
    have := congrFun h0 i
    simp only [Pi.zero_apply, Rat.cast_eq_zero] at this
    exact this)
  have := h.dotProduct_mulVec_pos hx'
  have e : star (fun i => (x i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ)) =
      ((x ⬝ᵥ (gramQ A *ᵥ x) : ℚ) : ℝ) := by
    simp [dotProduct, mulVec, gramQ, Matrix.map_apply]
  rw [e] at this
  exact_mod_cast this

/-- An odd integer is a unit of `ℤ₂`. -/
theorem isUnit_odd_padic_two (u : ℤ) (hu : u % 2 = 1) : IsUnit (u : ℤ_[2]) :=
  isUnit_int_padic 2 u (by omega)

/-- **Diagonal forms with unit parts congruent modulo 8 are equivalent over `ℤ₂`.** -/
theorem zpEquiv_diagonal_two {n : ℕ} (d d' : Fin n → ℤ)
    (h : ∀ i, ∃ (e : ℕ) (u u' k : ℤ), d i = 2 ^ e * u ∧ d' i = 2 ^ e * u' ∧ u % 2 = 1 ∧
    u' = u + 8 * k) :
    Cassels.ZpEquiv ((Matrix.diagonal d).map (Int.cast : ℤ → ℚ_[2]))
        ((Matrix.diagonal d').map Int.cast) := by
  choose e u u' k hd hd' hu hk using h
  have hw : ∀ i, ∃ z : ℤ_[2], z ^ 2 * (u i : ℤ_[2]) = (u' i : ℤ_[2]) ∧ IsUnit z := by
    intro i
    obtain ⟨v, hv⟩ := (isUnit_odd_padic_two (u i) (hu i)).exists_left_inv
    obtain ⟨z, hz, hzu⟩ := Composition.exists_sq_one_add_eight ((k i : ℤ_[2]) * v)
    refine ⟨z, ?_, hzu⟩
    rw [hz, hk i]
    push_cast
    linear_combination (8 * (k i : ℤ_[2])) * hv
  choose z hz hzu using hw
  have hdet : IsUnit (Matrix.diagonal z).det := by
    rw [Matrix.det_diagonal]
    exact ⟨∏ i, (hzu i).unit, by simp⟩
  refine ⟨Matrix.nonsingInvUnit (Matrix.diagonal z) hdet, ?_⟩
  have hmap : (Matrix.nonsingInvUnit (Matrix.diagonal z) hdet).val.map PadicInt.Coe.ringHom =
      Matrix.diagonal fun i => ((z i : ℤ_[2]) : ℚ_[2]) := by
    ext i j
    simp [Matrix.nonsingInvUnit, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hmap, Matrix.diagonal_transpose, Matrix.diagonal_map (Int.cast_zero),
    Matrix.diagonal_map (Int.cast_zero),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have h1 : ((z i ^ 2 * (u i : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) = ((u' i : ℤ_[2]) : ℚ_[2]) := by rw [hz i]
  push_cast at h1
  rw [hd i, hd' i]
  push_cast
  linear_combination (2 : ℚ_[2]) ^ e i * h1

/-- An integer prime to `p` has `p`-adic norm 1. -/
theorem norm_int_padic_eq_one (p : ℕ) [Fact p.Prime] (u : ℤ) (h : ¬ (p : ℤ) ∣ u) :
    ‖(u : ℚ_[p])‖ = 1 := by
  have := (PadicInt.isUnit_iff).mp (isUnit_int_padic p u h)
  simpa using this

/-- **A positive definite form not representing 1, by a box search.** If `HC = D·1` and
`2 Cᵢᵢ < (B+1)² D`, every vector of norm 1 lies in `[-B, B]ⁿ` (`Kneser.mem_boxList_of_eval`). -/
theorem ne_one_of_box {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : PosDefGram A)
    {C : Matrix (Fin n) (Fin n) ℤ}
    {D : ℤ} (hC : (ofMatrixZ A).hessian * C = D • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hD : 0 < D) {B : ℕ}
    (hB : ∀ i, 2 * C i i * 1 < ((B : ℤ) + 1) ^ 2 * D)
    (hbox : ∀ x ∈ Siegel.Kneser.boxList B n, x ⬝ᵥ (A *ᵥ x) ≠ 1) (x : Fin n → ℤ) :
        x ⬝ᵥ (A *ᵥ x) ≠ 1 :=
  fun h => hbox x (Siegel.Kneser.mem_boxList_of_eval (posDef_ofMatrixZ_of_posDefGram A hA) hC hD hB
    (by rw [eval_ofMatrixZ]; exact h)) h

/-- **Squares of `ℚ_p` among the integers prime to `p`** (`p` odd): the Legendre criterion. -/
theorem isSquare_int_padic_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) :
    IsSquare (d : ℚ_[p]) ↔ jacobiSym d p = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    have hdn : ‖(d : ℚ_[p])‖ = 1 :=
      le_antisymm (Padic.norm_int_le_one d)
        (not_lt.mp fun h => hd ((PadicInt.norm_int_lt_one_iff_dvd d).mp (by simpa using h)))
    have hn : ‖x‖ = 1 := by
      rw [hx, norm_mul] at hdn
      nlinarith [norm_nonneg x]
    let y : ℤ_[p] := ⟨x, (PadicInt.mem_subring_iff p).2 hn.le⟩
    have hy : (d : ℤ_[p]) = y * y := Subtype.ext (by simpa using hx)
    have hz : ((d : ℤ) : ZMod p) ≠ 0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p hz]
    refine ⟨PadicInt.toZMod y, ?_⟩
    have := congrArg PadicInt.toZMod hy
    rwa [map_intCast, map_mul] at this
  · intro hJ
    obtain ⟨z, hz⟩ := Binary.exists_sq_padic_odd hp2 hd hJ
    refine ⟨(z : ℚ_[p]), ?_⟩
    have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
    simpa [sq] using this.symm

end KimKimOh.Genera
