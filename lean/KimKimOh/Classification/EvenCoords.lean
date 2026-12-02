import Mathlib

/-!
# Coordinates of even sum (the code argument of Oh's Lemma 2.2)

For `n` vectors `x₁, …, xₙ` of `ℤᵐ` with `n < m`, the vectors `w ∈ 𝔽₂ᵐ` with `w · x̄ⱼ = 0` for all
`j` form a subspace `U` with at least `2^(m-n)` elements (`card_annihilator`). Each coordinate is
`1` on at most half of `U` (`card_coord_le`), so the weights of the nonzero elements of `U` sum to
at most `m |U| / 2`. If every nonzero `w` had weight at least `d` with
`(2^(m-n) - 1) d > m 2^(m-n-1)` and `2d > m`, this would fail; so some nonempty set `J` of fewer
than `d` coordinates has `∑_{i ∈ J} xᵢⱼ` even for all `j` (`exists_even_coords`). Then the `xⱼ` lie
in `D_J ⊥ ℤ^{Jᶜ}`, where `D_J` is the lattice of vectors of even coordinate sum: Oh, *Universal
ℤ-lattices of minimal rank*, Proc. AMS 128 (2000), Lemma 2.2.
-/

open Matrix

namespace KimKimOh.EvenCoords

variable {m n : ℕ}

/-- The constraints `w ↦ (w · x̄ⱼ)ⱼ`. -/
def annihilatorMap (X : Matrix (Fin m) (Fin n) ℤ) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun w j := ∑ i, w i * (X i j : ZMod 2)
  map_add' u v := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext j; simp [Finset.mul_sum, mul_assoc]

/-- The annihilator of the columns modulo 2. -/
def annihilator (X : Matrix (Fin m) (Fin n) ℤ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun w => annihilatorMap X w = 0

theorem mem_annihilator {X : Matrix (Fin m) (Fin n) ℤ} {w : Fin m → ZMod 2} :
    w ∈ annihilator X ↔ ∀ j, ∑ i, w i * (X i j : ZMod 2) = 0 := by
  simp [annihilator, funext_iff, annihilatorMap]

theorem add_mem_annihilator {X : Matrix (Fin m) (Fin n) ℤ} {u v : Fin m → ZMod 2}
    (hu : u ∈ annihilator X)
    (hv : v ∈ annihilator X) : u + v ∈ annihilator X := by
  simp only [annihilator, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
  rw [map_add, hu, hv, add_zero]

/-- **At least `2^(m-n)` elements.** -/
theorem card_annihilator (X : Matrix (Fin m) (Fin n) ℤ) : 2 ^ (m - n) ≤ (annihilator X).card := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker (annihilatorMap X)
  have h2 : Module.finrank (ZMod 2) (LinearMap.range (annihilatorMap X)) ≤ n := by
    simpa using Submodule.finrank_le (LinearMap.range (annihilatorMap X))
  have h3 : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by simp
  have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (annihilatorMap X))
  have hk : Nat.card (LinearMap.ker (annihilatorMap X)) = (annihilator X).card := by
    show Nat.card {u // u ∈ LinearMap.ker (annihilatorMap X)} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext u
    simp [annihilator]
  rw [← hk, hc, Nat.card_zmod]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The weight of `w`. -/
def weight (w : Fin m → ZMod 2) : ℕ := (Finset.univ.filter fun i => w i ≠ 0).card

theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- **Each coordinate is `1` on at most half of the annihilator.** -/
theorem card_coord_le (X : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    2 * ((annihilator X).filter fun w => w i ≠ 0).card ≤ (annihilator X).card := by
  classical
  set A := (annihilator X).filter fun w => w i ≠ 0
  set B := (annihilator X).filter fun w => ¬ (w i ≠ 0)
  have hAB : A.card + B.card = (annihilator X).card := Finset.card_filter_add_card_filter_not _
  by_cases hA : A.Nonempty
  · obtain ⟨u, hu⟩ := hA
    rw [Finset.mem_filter] at hu
    -- translation by `u` maps `A` into `B`
    have hinj : A.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun w => w + u) (fun w hw => ?_) (fun w _ w' _ h => ?_)
      · rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢
        refine ⟨add_mem_annihilator hw.1 hu.1, ?_⟩
        rcases zmod2_cases (w i) with h | h
        · exact absurd h hw.2
        rcases zmod2_cases (u i) with h' | h'
        · exact absurd h' hu.2
        simp only [Pi.add_apply, h, h', not_not]; decide
      · simpa using h
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.card_empty]; omega

/-- The total weight of the annihilator is at most `m |U| / 2`. -/
theorem sum_weight_le (X : Matrix (Fin m) (Fin n) ℤ) : 2 * ∑ w ∈ annihilator X,
    weight w ≤ m * (annihilator X).card := by
  classical
  have : ∑ w ∈ annihilator X, weight w = ∑ i : Fin m,
      ((annihilator X).filter fun w => w i ≠ 0).card := by
    simp only [weight, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [this, Finset.mul_sum]
  calc ∑ i : Fin m, 2 * ((annihilator X).filter fun w => w i ≠ 0).card ≤ ∑ _i : Fin m,
      (annihilator X).card :=
        Finset.sum_le_sum fun i _ => card_coord_le X i
    _ = m * (annihilator X).card := by simp

/-- **A small nonempty set of coordinates of even sum** (the code argument of Oh's Lemma 2.2). -/
theorem exists_even_coords (X : Matrix (Fin m) (Fin n) ℤ) (d : ℕ) (hd : m < 2 * d)
    (hplot : m * 2 ^ (m - n) < 2 * (2 ^ (m - n) - 1) * d) :
    ∃ J : Finset (Fin m), J.Nonempty ∧ J.card < d ∧ ∀ j, (2 : ℤ) ∣ ∑ i ∈ J, X i j := by
  classical
  by_contra hcon
  push Not at hcon
  -- every nonzero element of the annihilator has weight at least `d`
  have hwt : ∀ w ∈ annihilator X, w ≠ 0 → d ≤ weight w := by
    intro w hwU hw0
    by_contra hlt
    push Not at hlt
    set J := Finset.univ.filter fun i => w i ≠ 0
    have hJ : J.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hw0; funext i
      by_contra hi
      have : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [h] at this; simp at this
    obtain ⟨j, hj⟩ := hcon J hJ hlt
    apply hj
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have := mem_annihilator.mp hwU j
    push_cast
    rw [← this, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => w i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ w i ≠ 0), w i * (X i j : ZMod 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_filter, not_not] at hi; rw [hi.2, zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rcases zmod2_cases (w i) with h | h
    · exact absurd h hi.2
    · rw [h, one_mul]
  -- sum over the nonzero elements
  have h0 : (0 : Fin m → ZMod 2) ∈ annihilator X := by simp [annihilator]
  have hsum : ((annihilator X).card - 1) * d ≤ ∑ w ∈ annihilator X, weight w := by
    have e : ∑ w ∈ annihilator X, weight w = ∑ w ∈ (annihilator X).erase 0, weight w := by
      rw [← Finset.sum_erase_add _ _ h0]; simp [weight]
    rw [e, ← Finset.card_erase_of_mem h0]
    calc ((annihilator X).erase 0).card * d = ∑ _w ∈ (annihilator X).erase 0, d := by simp
      _ ≤ ∑ w ∈ (annihilator X).erase 0, weight w := Finset.sum_le_sum fun w hw =>
          hwt w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
  have hle := sum_weight_le X
  have hU := card_annihilator X
  -- `(U - 1) d ≤ m U / 2` with `U ≥ 2^(m-n)` and `2d > m` contradicts `hplot`
  set U := (annihilator X).card
  set U₀ := 2 ^ (m - n)
  have hU1 : 1 ≤ U₀ := Nat.one_le_two_pow
  have key : 2 * ((U - 1) * d) ≤ m * U := le_trans (Nat.mul_le_mul_left 2 hsum) hle
  have : 2 * ((U₀ - 1) * d) ≤ m * U₀ := by
    -- `U ↦ 2 (U - 1) d - m U` is nondecreasing since `2d > m`
    obtain ⟨t, ht⟩ : ∃ t, U = U₀ + t := ⟨U - U₀, by omega⟩
    rw [ht] at key
    have : 2 * ((U₀ + t - 1) * d) = 2 * ((U₀ - 1) * d) + 2 * (t * d) := by
      rw [show U₀ + t - 1 = (U₀ - 1) + t by omega]; ring
    nlinarith
  nlinarith

end KimKimOh.EvenCoords
