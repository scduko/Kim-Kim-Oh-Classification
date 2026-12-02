import KimKimOh.Classification.Sufficiency8.Code
import KimKimOh.Classification.Sufficiency6.Code

/-!
# A word of weight 3 to 5 in the annihilator of `ℤ^{10×6}` modulo 2

For `X : ℤ^{10×6}` the annihilator `A` of the columns modulo 2 has at least 16 elements. Suppose it
has no word of weight 3, 4 or 5. The words of weight at most 2 then form a subgroup `S`
(`weight (u + v) ≤ 4`).
* `|S| ≥ 5`: three independent words of `S`, all seven combinations of weight 1 or 2, which no
  counts allow (`check_low`, the check of `Classification/Sufficiency8/Code.lean`).
* `|S| ≤ 2`: three words independent modulo `S`, all seven combinations of weight at least 6: their
  weights add up to more than `4 · 10` (`check_high`).
* `|S| = 4`, `S = {0, a, b, a + b}`: there are coordinates `i ≠ j` at which no nonzero word of `S`
  vanishes at both. Two independent words `c`, `d` of the annihilator vanishing at `i` and `j`
  (adjoining the columns `eᵢ`, `eⱼ` to `X`, `augment`) are outside `S`, as is `c + d`, so all three
  have weight at least 6; but their supports lie in the other eight coordinates, so
  `weight c + weight d + weight (c + d) ≤ 16` (`weight_add`, `weight_add_le_two`).
-/

namespace KimKimOh.Classification.Sufficiency6

open EvenCoords Classification.Sufficiency8

variable {m k : ℕ}

/-! ### Three words -/

/-- No three words have all seven combinations of weight in `V`, if `Check m V` holds. -/
theorem no_three_words {V : List ℕ} (hV : Check m V) (w : Fin 3 → Fin m → ZMod 2)
    (hW : ∀ c, 0 < c → c < 8 → weight (combination w c) ∈ V) : False := by
  have hV' : ∀ x ∈ Wof (count w), x ∈ V := by
    simp only [Wof, List.mem_map, List.mem_range]
    rintro x ⟨k, hk, rfl⟩
    rw [← weight_combination w (show k + 1 < 8 by omega)]
    exact hW _ (by omega) (by omega)
  have h1 := not_consistent hV (Wof (count w)) (by simp [Wof]) hV'
  have h2 := consistent_Wof (count w) (count_length w) (count_sum w)
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem check_low : Check 10 [1, 2] := by unfold Check; decide +kernel

theorem check_high : Check 10 [6, 7, 8, 9, 10] := by unfold Check; decide +kernel

/-! ### Augmented matrices -/

/-- `X` with the column `eⱼ` appended: its annihilator is that of `X` within `{v : vⱼ = 0}`. -/
def augment {n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) (j : Fin m) : Matrix (Fin m) (Fin (n + 1)) ℤ :=
  Matrix.of fun r c => Fin.lastCases (if r = j then 1 else 0) (fun c' => X r c') c

theorem mem_annihilator_augment {n : ℕ} {X : Matrix (Fin m) (Fin n) ℤ} {j : Fin m}
    {v : Fin m → ZMod 2} :
    v ∈ annihilator (augment X j) ↔ v ∈ annihilator X ∧ v j = 0 := by
  simp only [mem_annihilator, Fin.forall_fin_succ', augment, Matrix.of_apply,
    Fin.lastCases_castSucc,
    Fin.lastCases_last]
  refine and_congr Iff.rfl ?_
  simp [apply_ite (fun x : ℤ => (x : ZMod 2))]

theorem add_add_cancel (u v : Fin m → ZMod 2) : u + (u + v) = v := by
  funext i
  simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem smul_mem_of {T : Finset (Fin m → ZMod 2)} (h0 : (0 : Fin m → ZMod 2) ∈ T)
    {u : Fin m → ZMod 2}
    (hu : u ∈ T) (t : ZMod 2) : (fun i => t * u i) ∈ T := by
  rcases zmod2_cases t with rfl | rfl
  · have e : (fun i => (0 : ZMod 2) * u i) = 0 := by funext i; simp
    rw [e]; exact h0
  · simpa using hu

theorem weight_add_le_two {u w : Fin m → ZMod 2} {i j : Fin m} (hij : i ≠ j) (hui : u i = 0)
    (hwi : w i = 0)
    (huj : u j = 0) (hwj : w j = 0) : weight u + weight w + 2 ≤ m + overlap u w := by
  have h : ∀ k, ((if u k ≠ 0 then 1 else 0) + (if w k ≠ 0 then 1 else 0) +
      (if k = i then 1 else 0) +
      (if k = j then 1 else 0) : ℕ) ≤ 1 + (if u k ≠ 0 ∧ w k ≠ 0 then 1 else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hui, hwi, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [huj, hwj, hki]
      · simp only [hki, hkj, ite_false, add_zero]
        split_ifs <;> simp_all
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => h k
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  rw [weight_eq_sum, weight_eq_sum, overlap]
  omega

/-- **A word of weight 3 to 5** in the annihilator modulo 2 of a matrix `ℤ^{10×6}`. -/
theorem exists_weight_three_five (X : Matrix (Fin 10) (Fin 6) ℤ) : ∃ v ∈ annihilator X,
    3 ≤ weight v ∧ weight v ≤ 5 := by
  classical
  by_contra H
  push Not at H
  have hA : 16 ≤ (annihilator X).card := by simpa using card_annihilator X
  have hdich : ∀ v ∈ annihilator X, weight v ≤ 2 ∨ 6 ≤ weight v := fun v hv => by
    by_contra h
    push Not at h
    have := H v hv (by omega)
    omega
  set S := (annihilator X).filter fun v => weight v ≤ 2 with hS
  have h0S : (0 : Fin 10 → ZMod 2) ∈ S := by
    simp only [hS, Finset.mem_filter]
    exact ⟨zero_mem_annihilator X, by simp [weight]⟩
  have hSadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    intro u hu v hv
    simp only [hS, Finset.mem_filter] at hu hv ⊢
    refine ⟨add_mem_annihilator hu.1 hv.1, ?_⟩
    have := weight_add u v
    rcases hdich _ (add_mem_annihilator hu.1 hv.1) with h | h
    · exact h
    · omega
  have hnotS : ∀ v ∈ annihilator X, v ∉ S → 6 ≤ weight v := fun v hv hvS => by
    rcases hdich v hv with h | h
    · exact absurd (by simp only [hS, Finset.mem_filter]; exact ⟨hv, h⟩) hvS
    · exact h
  have hwt10 : ∀ v : Fin 10 → ZMod 2, weight v ≤ 10 := fun v => weight_le v
  have hpos : ∀ v : Fin 10 → ZMod 2, v ≠ 0 → 0 < weight v := fun v h => weight_pos h
  by_cases h5 : 5 ≤ S.card
  · -- three independent words of weight at most 2
    obtain ⟨a, ha, ha0⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (s := {0}) (t := S) (by simp; omega)
    obtain ⟨b, hb, hb0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, a}) (t := S)
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    obtain ⟨c, hc, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, a, b, a + b}) (t := S)
      (lt_of_le_of_lt Finset.card_le_four (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha0 hb0 hc0
    refine no_three_words check_low ![a, b, c] fun k hk0 hk8 => ?_
    have hmem : combination ![a, b, c] k ∈ S :=
      hSadd _ (hSadd _ (smul_mem_of h0S ha _) _ (smul_mem_of h0S hb _)) _ (smul_mem_of h0S hc _)
    have hne : combination ![a, b, c] k ≠ 0 := by
      have e : combination ![a, b, c] k = bitz k 0 • a + bitz k 1 • b + bitz k 2 • c := by
        funext i; simp [combination, smul_eq_mul]
      obtain ⟨k, rfl⟩ : ∃ k' : Fin 8, (k' : ℕ) = k := ⟨⟨k, hk8⟩, rfl⟩
      rw [e]
      fin_cases k
      · exact absurd hk0 (by decide)
      all_goals simp only [bitz, Nat.testBit, Nat.reduceShiftRight, Nat.reduceBneDiff,
        Nat.one_and_eq_mod_two, Nat.reduceMod, ne_eq, Bool.false_eq_true, ↓reduceIte,
        one_smul, zero_smul,
        add_zero, zero_add]
      all_goals first
        | exact ha0 | exact hb0.1 | exact hc0.1
        | (rw [add_eq_zero_iff2]; first
            | exact fun h => hb0.2 h.symm | exact fun h => hc0.2.1 h.symm
            | exact fun h => hc0.2.2.1 h.symm | exact fun h => hc0.2.2.2 h.symm)
    simp only [hS, Finset.mem_filter] at hmem
    have := hpos _ hne
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  by_cases h2 : S.card ≤ 2
  · -- three words independent modulo `S`
    obtain ⟨s, hs⟩ : ∃ s : Fin 10 → ZMod 2, S ⊆ {0, s} := by
      obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.mp
        (show (S.erase 0).card ≤ 1 by rw [Finset.card_erase_of_mem h0S]; omega)
      refine ⟨s, fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · simp [hv0]
      · have := hs (Finset.mem_erase.mpr ⟨hv0, hv⟩)
        simp only [Finset.mem_singleton] at this
        simp [this]
    -- a coordinate `j` with `s j ≠ 0` (or any, if `s = 0`)
    obtain ⟨j, hj⟩ : ∃ j : Fin 10, s = 0 ∨ s j ≠ 0 := by
      by_cases hs0 : s = 0
      · exact ⟨0, Or.inl hs0⟩
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hs0
        exact ⟨j, Or.inr hj⟩
    obtain ⟨w, hw, hind⟩ :=
        exists_indep (augment X j) (by simpa using card_annihilator (augment X j))
    refine no_three_words check_high w fun k hk0 hk8 => ?_
    have hmem := combination_mem_annihilator hw k
    rw [mem_annihilator_augment] at hmem
    have hne := hind k hk0 hk8
    have hnS : combination w k ∉ S := by
      intro h
      have := hs h
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hne h'
      · rcases hj with hj | hj
        · exact hne (h'.trans hj)
        · exact hj (h' ▸ hmem.2)
    have := hnotS _ hmem.1 hnS
    have := hwt10 (combination w k)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · -- `S = {0, a, b', a + b'}`
    obtain ⟨a, ha, ha0⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (s := {0}) (t := S) (by simp; omega)
    obtain ⟨b, hb, hb0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, a}) (t := S)
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha0 hb0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
    -- `b'` with `b' i = 0`
    obtain ⟨b', hb', hb'0, hb'a, hb'i⟩ : ∃ b' ∈ S, b' ≠ 0 ∧ b' ≠ a ∧ b' i = 0 := by
      by_cases hbi : b i = 0
      · exact ⟨b, hb, hb0.1, hb0.2, hbi⟩
      · refine ⟨a + b, hSadd _ ha _ hb, ?_, ?_, ?_⟩
        · rw [Ne, add_eq_zero_iff2]; exact fun h => hb0.2 h.symm
        · intro h
          have : b = 0 := by rw [← add_add_cancel a b, h]; exact add_eq_zero_iff2.mpr rfl
          exact hb0.1 this
        · simp only [Pi.add_apply]
          rcases zmod2_cases (a i) with h | h
          · exact absurd h hi
          · rcases zmod2_cases (b i) with h' | h'
            · exact absurd h' hbi
            · rw [h, h']; decide
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb'0
    have hab : a + b' ∈ S := hSadd _ ha _ hb'
    -- the nonzero elements of `{0, a, b', a + b'}` are nonzero at `i` or `j`
    have hS4 : ∀ v ∈ S, v ≠ 0 → v i ≠ 0 ∨ v j ≠ 0 := by
      have hsub : ({0, a, b', a + b'} : Finset (Fin 10 → ZMod 2)) ⊆ S := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({0, a, b', a + b'} : Finset (Fin 10 → ZMod 2)).card = 4 := by
        have h1 : a + b' ≠ 0 := by rw [Ne, add_eq_zero_iff2]; exact fun h => hb'a h.symm
        have h2 : a + b' ≠ a := by
          intro h; apply hb'0
          rw [← add_add_cancel a b', h]; exact add_eq_zero_iff2.mpr rfl
        have h3 : a + b' ≠ b' := by
          intro h; apply ha0
          have : a + b' = 0 + b' := by rw [h, zero_add]
          exact add_right_cancel this
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha0, Ne.symm hb'0, Ne.symm h1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hb'a, Ne.symm h2]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h3]), Finset.card_singleton]
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro v hv hv0
      rw [← heq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl hv0
      · exact Or.inl hi
      · exact Or.inr hj
      · left; simp only [Pi.add_apply, hb'i, add_zero]; exact hi
    -- two words vanishing at `i` and `j`
    have hij : i ≠ j := fun h => hj (h ▸ hb'i)
    have hA2 : 4 ≤ (annihilator (augment (augment X i) j)).card := by
      simpa using card_annihilator (augment (augment X i) j)
    obtain ⟨c, hc, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0})
      (t := annihilator (augment (augment X i) j)) (by simp; omega)
    obtain ⟨d, hd, hd0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, c})
      (t := annihilator (augment (augment X i) j)) (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0 hd0
    have hcd := add_mem_annihilator hc hd
    rw [mem_annihilator_augment, mem_annihilator_augment] at hc hd hcd
    have hcd0 : c + d ≠ 0 := by rw [Ne, add_eq_zero_iff2]; exact fun h => hd0.2 h.symm
    have hout : ∀ v : Fin 10 → ZMod 2, (v ∈ annihilator X ∧ v i = 0) ∧ v j = 0 → v ≠ 0 →
        6 ≤ weight v :=
      fun v hv hv0 => hnotS v hv.1.1 fun hvS => by
        rcases hS4 v hvS hv0 with h | h
        · exact h hv.1.2
        · exact h hv.2
    have h1 := hout c hc hc0
    have h2 := hout d hd hd0.1
    have h3 := hout (c + d) hcd hcd0
    have h4 := weight_add c d
    have h5 := weight_add_le_two hij hc.1.2 hd.1.2 hc.2 hd.2
    omega

end KimKimOh.Classification.Sufficiency6
