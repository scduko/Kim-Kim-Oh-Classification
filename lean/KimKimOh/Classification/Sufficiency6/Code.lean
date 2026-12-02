import KimKimOh.Classification.Sufficiency8.Code

/-!
# The annihilator modulo 2 of a matrix `ℤ^{8×6}`

The annihilator `U ⊆ 𝔽₂⁸` of the columns of `X : ℤ^{8×6}` modulo 2 has at least 4 elements
(`EvenCoords.card_annihilator`). Either it has a word of weight 2 to 6, or it contains `eᵢ` and `𝟙`,
and no nonzero word of `U` vanishes at `i` and at a second coordinate (`code8`): two independent
words `u`, `w` with weights in `{1, 7, 8}` satisfy
`weight(u + w) + 2·overlap = weight u + weight w ≤ 8 + overlap` (`weight_add`, `weight_add_le`),
which forces the weights `1, 7, 8`; a word of weight 1 other than `eᵢ` would give `eᵢ + e_k` of
weight 2.
-/

namespace KimKimOh.Classification.Sufficiency6

open EvenCoords Classification.Sufficiency8

theorem weight_eq_sum {m : ℕ} (v : Fin m → ZMod 2) : weight v = ∑ i, if v i ≠ 0 then 1 else 0 := by
  unfold weight; rw [Finset.card_filter]

/-- The overlap of the supports of two words. -/
def overlap {m : ℕ} (u w : Fin m → ZMod 2) : ℕ := ∑ i, if u i ≠ 0 ∧ w i ≠ 0 then 1 else 0

theorem weight_add {m : ℕ} (u w : Fin m → ZMod 2) : weight (u + w) + 2 * overlap u w =
    weight u + weight w := by
  simp only [weight_eq_sum, overlap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (w i) with h2 | h2 <;>
    simp [h1, h2, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem weight_add_le {m : ℕ} (u w : Fin m → ZMod 2) : weight u + weight w ≤ m + overlap u w := by
  have h : ∑ i : Fin m, ((if u i ≠ 0 then 1 else 0) + (if w i ≠ 0 then 1 else 0)) ≤
      ∑ i : Fin m, (1 + if u i ≠ 0 ∧ w i ≠ 0 then 1 else 0) :=
    Finset.sum_le_sum fun i _ => by
      rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (w i)
          with h2 | h2 <;> simp [h1, h2]
  simpa [weight_eq_sum, overlap, Finset.sum_add_distrib] using h

theorem weight_pos {m : ℕ} {v : Fin m → ZMod 2} (h : v ≠ 0) : 0 < weight v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩

theorem eq_single_of_weight {m : ℕ} {v : Fin m → ZMod 2} (h : weight v = 1) : ∃ i,
    v = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun k => ?_⟩
  have hk : k ∈ Finset.univ.filter (fun i => v i ≠ 0) ↔ k = i := by rw [hi, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  by_cases hki : k = i
  · subst hki
    rw [Pi.single_eq_same]
    rcases zmod2_cases (v k) with h1 | h1
    · exact absurd (hk.mpr rfl) (by simp [h1])
    · exact h1
  · rw [Pi.single_eq_of_ne hki]
    by_contra h0
    exact hki (hk.mp h0)

theorem eq_one_of_weight {m : ℕ} {v : Fin m → ZMod 2} (h : weight v = m) : v = fun _ => 1 := by
  have hu : Finset.univ.filter (fun i => v i ≠ 0) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
  funext k
  have : v k ≠ 0 := by simpa using (Finset.ext_iff.mp hu k).mpr (Finset.mem_univ _)
  rcases zmod2_cases (v k) with h1 | h1
  · exact absurd h1 this
  · exact h1

theorem weight_single {m : ℕ} (i : Fin m) : weight (Pi.single i (1 : ZMod 2)) = 1 := by
  unfold weight
  rw [Finset.card_eq_one]
  exact ⟨i, by ext k; by_cases h : k = i <;> simp [h]⟩

theorem overlap_single {m : ℕ} {i k : Fin m} (h : k ≠ i) :
    overlap (Pi.single k (1 : ZMod 2)) (Pi.single i 1) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = k
  · subst hj; simp [h]
  · simp [Pi.single_apply, hj]

/-- **The annihilator of `ℤ^{8×6}`**: a word of weight 2 to 6, or `eᵢ, 𝟙 ∈ U` and no other word
vanishing at `i` and at a second coordinate. -/
theorem code8 (X : Matrix (Fin 8) (Fin 6) ℤ) :
    (∃ v ∈ annihilator X, 2 ≤ weight v ∧ weight v ≤ 6) ∨
      ∃ i : Fin 8, Pi.single i 1 ∈ annihilator X ∧ (fun _ => 1) ∈ annihilator X ∧
        ∀ j ≠ i, ∀ v ∈ annihilator X, v i = 0 → v j = 0 → v = 0 := by
  classical
  by_cases H : ∃ v ∈ annihilator X, 2 ≤ weight v ∧ weight v ≤ 6
  · exact Or.inl H
  right
  have H' : ∀ v ∈ annihilator X, v ≠ 0 → weight v = 1 ∨ 7 ≤ weight v := by
    intro v hv h0
    have := weight_pos h0
    by_contra hc
    exact H ⟨v, hv, by omega, by omega⟩
  have hc : 4 ≤ (annihilator X).card := by simpa using card_annihilator X
  obtain ⟨w₀, hw₀, h₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {0}) (t := annihilator X) (by simp; omega)
  obtain ⟨w₁, hw₁, h₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {0, w₀}) (t := annihilator X) (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h₀ h₁
  have hs : w₀ + w₁ ≠ 0 := fun h => h₁.2 (add_eq_zero_iff2.mp h).symm
  have hws := add_mem_annihilator hw₀ hw₁
  have e1 := H' _ hw₀ h₀
  have e2 := H' _ hw₁ h₁.1
  have e3 := H' _ hws hs
  have l1 := weight_le w₀
  have l2 := weight_le w₁
  have l3 := weight_le (w₀ + w₁)
  have a1 := weight_add w₀ w₁
  have a2 := weight_add_le w₀ w₁
  obtain ⟨u, hu, hu1⟩ : ∃ u ∈ annihilator X, weight u = 1 := by
    rcases e1 with h | h
    · exact ⟨_, hw₀, h⟩
    rcases e2 with h' | h'
    · exact ⟨_, hw₁, h'⟩
    rcases e3 with h'' | h''
    · exact ⟨_, hws, h''⟩
    omega
  obtain ⟨o, ho, ho8⟩ : ∃ o ∈ annihilator X, weight o = 8 := by
    by_cases g1 : weight w₀ = 8
    · exact ⟨_, hw₀, g1⟩
    by_cases g2 : weight w₁ = 8
    · exact ⟨_, hw₁, g2⟩
    by_cases g3 : weight (w₀ + w₁) = 8
    · exact ⟨_, hws, g3⟩
    exfalso
    omega
  obtain ⟨i, rfl⟩ := eq_single_of_weight hu1
  obtain rfl := eq_one_of_weight (m := 8) ho8
  refine ⟨i, hu, ho, fun j hji v hv hvi hvj => ?_⟩
  by_contra hv0
  have h6 : weight v ≤ 6 := by
    unfold weight
    calc (Finset.univ.filter fun k => v k ≠ 0).card ≤ ((Finset.univ.erase i).erase j).card := by
          refine Finset.card_le_card fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => hk (by rw [h]; exact hvj), fun h => hk (by rw [h]; exact hvi)⟩
      _ = 6 := by
          rw [Finset.card_erase_of_mem (by simp [hji]),
              Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp
  rcases H' v hv hv0 with h1 | h1
  · obtain ⟨k, rfl⟩ := eq_single_of_weight h1
    have hki : k ≠ i := by rintro rfl; simp at hvi
    have hw := weight_add (Pi.single k (1 : ZMod 2)) (Pi.single i 1)
    rw [overlap_single hki, weight_single, weight_single] at hw
    exact H ⟨_, add_mem_annihilator hv hu, by omega, by omega⟩
  · omega

end KimKimOh.Classification.Sufficiency6
