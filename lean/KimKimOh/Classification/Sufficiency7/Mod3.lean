import Mathlib

/-!
# The annihilator modulo a prime

For `X : ℤ^{m×n}` and a prime `p`, the vectors `w ∈ 𝔽_pᵐ` with `w · x̄ⱼ = 0` for every column form a
subspace with at least `p^(m-n)` elements (`card_annihilatorP`, as `EvenCoords.card_annihilator` for
`p = 2`).

For `p = 3`: if every nonzero vector of the annihilator has full support, the annihilator is
`{0, v, −v}` (`annihilator3_eq_of_full`): for `u ∉ {0, ±v}`, one of `u ± v` vanishes at the first
coordinate.
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

variable {m n : ℕ}

/-- The constraints `w ↦ (w · x̄ⱼ)ⱼ` modulo `p`. -/
def annihilatorMapP (p : ℕ) (X : Matrix (Fin m) (Fin n) ℤ) :
    (Fin m → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) where
  toFun w j := ∑ i, w i * (X i j : ZMod p)
  map_add' u v := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext j; simp [Finset.mul_sum, mul_assoc]

/-- The annihilator of the columns modulo `p`. -/
def annihilatorP (p : ℕ) [NeZero p] (X : Matrix (Fin m) (Fin n) ℤ) : Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun w => annihilatorMapP p X w = 0

theorem mem_annihilatorP {p : ℕ} [NeZero p] {X : Matrix (Fin m) (Fin n) ℤ} {w : Fin m → ZMod p} :
    w ∈ annihilatorP p X ↔ ∀ j, ∑ i, w i * (X i j : ZMod p) = 0 := by
  simp [annihilatorP, funext_iff, annihilatorMapP]

theorem add_mem_annihilatorP {p : ℕ} [NeZero p] {X : Matrix (Fin m) (Fin n) ℤ}
    {u v : Fin m → ZMod p}
    (hu : u ∈ annihilatorP p X) (hv : v ∈ annihilatorP p X) : u + v ∈ annihilatorP p X := by
  simp only [annihilatorP, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
  rw [map_add, hu, hv, add_zero]

theorem neg_mem_annihilatorP {p : ℕ} [NeZero p] {X : Matrix (Fin m) (Fin n) ℤ} {u : Fin m → ZMod p}
    (hu : u ∈ annihilatorP p X) : -u ∈ annihilatorP p X := by
  simp only [annihilatorP, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rw [map_neg, hu, neg_zero]

/-- **At least `p^(m-n)` elements.** -/
theorem card_annihilatorP (p : ℕ) [Fact p.Prime] (X : Matrix (Fin m) (Fin n) ℤ) : p ^ (m - n) ≤
    (annihilatorP p X).card := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker (annihilatorMapP p X)
  have h2 : Module.finrank (ZMod p) (LinearMap.range (annihilatorMapP p X)) ≤ n := by
    simpa using Submodule.finrank_le (LinearMap.range (annihilatorMapP p X))
  have h3 : Module.finrank (ZMod p) (Fin m → ZMod p) = m := by simp
  have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker (annihilatorMapP p X))
  have hk : Nat.card (LinearMap.ker (annihilatorMapP p X)) = (annihilatorP p X).card := by
    show Nat.card {u // u ∈ LinearMap.ker (annihilatorMapP p X)} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext u
    simp [annihilatorP]
  rw [← hk, hc, Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

theorem zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

/-- **Full supports.** If every nonzero vector of the annihilator modulo 3 has full support, and
`v ≠ 0` is one of them, the annihilator is `{0, v, −v}`. -/
theorem annihilator3_eq_of_full {X : Matrix (Fin (m + 1)) (Fin n) ℤ}
    (hfull : ∀ u ∈ annihilatorP 3 X, u ≠ 0 → ∀ a, u a ≠ 0) {v : Fin (m + 1) → ZMod 3}
    (hv : v ∈ annihilatorP 3 X)
    (hv0 : v ≠ 0) : ∀ u ∈ annihilatorP 3 X, u = 0 ∨ u = v ∨ u = -v := by
  intro u hu
  by_contra hc
  push Not at hc
  obtain ⟨hu0, huv, hun⟩ := hc
  have h1 : u - v ≠ 0 := fun h => huv (sub_eq_zero.mp h)
  have h2 : u + v ≠ 0 := fun h => hun (eq_neg_of_add_eq_zero_left h)
  have hm : u - v ∈ annihilatorP 3 X := by
    rw [sub_eq_add_neg]; exact add_mem_annihilatorP hu (neg_mem_annihilatorP hv)
  have hp : u + v ∈ annihilatorP 3 X := add_mem_annihilatorP hu hv
  have a1 := hfull _ hm h1 0
  have a2 := hfull _ hp h2 0
  have b1 := hfull u hu hu0 0
  have b2 := hfull v hv hv0 0
  simp only [Pi.sub_apply, Pi.add_apply, ne_eq] at a1 a2
  rcases zmod3_cases (u 0) with h | h | h <;> rcases zmod3_cases (v 0) with h' | h' | h' <;>
    simp_all <;> revert a1 a2 <;> decide

end KimKimOh.Classification.Sufficiency7
