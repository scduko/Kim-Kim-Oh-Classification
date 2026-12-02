import KimKimOh.Classification.EvenCoords

/-!
# A word of weight 3 to 9 (or 2 to 6) in the annihilator modulo 2

For `X : ℤ^{m×k}` with `m ≥ k + 3` the annihilator `U` of the columns modulo 2 has at least 8
elements (`EvenCoords.card_annihilator`), so it contains three independent words `w₀, w₁, w₂`. The
combination `∑ cₖ wₖ` is nonzero at a coordinate `i` exactly when the pattern
`(w₀ i, w₁ i, w₂ i) ∈ 𝔽₂³` has odd dot product with `c` (`combination_ne_zero_iff`). So the seven
weights `W_c` are sums of the numbers `n_t` of coordinates with each nonzero pattern `t`
(`weight_combination`), and conversely `∑_c W_c = 4 ∑_t n_t` and
`∑_{c·t = 1} W_c = 2 n_t + 2 ∑_s n_s` (`sum_Wof`, `psum_Wof`). If all seven weights lay in a set
`V`, a check over the `|V|⁷` weight vectors shows that none comes from counts `n_t ≥ 0` with
`∑ n_t ≤ m` (`exists_weight_not_mem`).

* `ℤ^{11×8}`, `V = {1, 2, 10, 11}`: a word of weight 3 to 9 (`exists_weight_three_nine`), step 1 of
  the argument for sublattices of `I₁₁` of rank 8 (`docs/CLASSIFICATION.md`, section *Oh's
  Theorem 3.1 and the case `⟨9⟩ ⊥ I₈`*);
* `ℤ^{10×7}`, `V = {1, 7, 8, 9, 10}`: a word of weight 2 to 6 (`exists_weight_two_six`), for
  sublattices of `I₁₀` of rank 7.
-/

namespace KimKimOh.Classification.Sufficiency8

open EvenCoords

/-! ### The check over weight vectors -/

/-- The dot product modulo 2 of two patterns of `𝔽₂³`, encoded by their bits. -/
def odot (c t : ℕ) : Bool :=
  xor (xor (c.testBit 0 && t.testBit 0) (c.testBit 1 && t.testBit 1)) (c.testBit 2 && t.testBit 2)

/-- The weight of the combination `c` for the counts `n₁, …, n₇` of the nonzero patterns. -/
def wtc (n : List ℕ) (c : ℕ) : ℕ :=
  ((List.range 7).map fun k => if odot c (k + 1) then n.getD k 0 else 0).sum

/-- The seven weights `[W₁, …, W₇]` of the counts `n`. -/
def Wof (n : List ℕ) : List ℕ := (List.range 7).map fun k => wtc n (k + 1)

/-- `∑_{c : c·t = 1} W_c` for weights `W = [W₁, …, W₇]`. -/
def psum (W : List ℕ) (t : ℕ) : ℕ :=
  ((List.range 7).map fun k => if odot (k + 1) t then W.getD k 0 else 0).sum

/-- The weights `W` come from counts `n_t ≥ 0` with `∑ n_t ≤ m`: `∑ W = 4 N` with `N ≤ m`, and
`∑_{c·t = 1} W_c = 2 n_t + 2 N` with `n_t ≥ 0`. -/
def consistent (m : ℕ) (W : List ℕ) : Bool :=
  W.sum % 4 == 0 && W.sum / 4 ≤ m &&
    (List.range 7).all fun k => psum W (k + 1) % 2 == 0 && W.sum / 4 ≤ psum W (k + 1) / 2

/-- No weight vector in `V⁷` comes from counts with `∑ n_t ≤ m`. -/
def Check (m : ℕ) (V : List ℕ) : Prop :=
  V.all (fun a => V.all fun b => V.all fun c => V.all fun d =>
    V.all fun e => V.all fun f => V.all fun g => !consistent m [a, b, c, d, e, f, g]) = true

/-- **The check** for `ℤ^{11×8}`: no weight vector in `{1, 2, 10, 11}⁷` comes from counts. -/
theorem check11 : Check 11 [1, 2, 10, 11] := by unfold Check; decide +kernel

/-- **The check** for `ℤ^{10×7}`: no weight vector in `{1, 7, 8, 9, 10}⁷` comes from counts. -/
theorem check10 : Check 10 [1, 7, 8, 9, 10] := by unfold Check; decide +kernel

theorem not_consistent {m : ℕ} {V : List ℕ} (hV : Check m V) (W : List ℕ) (hl : W.length = 7)
    (hW : ∀ x ∈ W, x ∈ V) : consistent m W = false := by
  match W, hl with
  | [a, b, c, d, e, f, g], _ =>
    have h := hV
    simp only [Check, List.all_eq_true] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hW
    simpa using h a hW.1 b hW.2.1 c hW.2.2.1 d hW.2.2.2.1 e hW.2.2.2.2.1 f hW.2.2.2.2.2.1 g
        hW.2.2.2.2.2.2

theorem sum_Wof (n : List ℕ) (hn : n.length = 7) : (Wof n).sum = 4 * n.sum := by
  match n, hn with
  | [a, b, c, d, e, f, g], _ =>
    simp [Wof, wtc, odot, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, Nat.testBit]
    ring

theorem psum_Wof (n : List ℕ) (hn : n.length = 7) {k : ℕ} (hk : k < 7) :
    psum (Wof n) (k + 1) = 2 * n.getD k 0 + 2 * n.sum := by
  match n, hn with
  | [a, b, c, d, e, f, g], _ =>
    interval_cases k <;>
      simp [Wof, psum, wtc, odot, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl,
          Nat.testBit] <;> ring

theorem consistent_Wof {m : ℕ} (n : List ℕ) (hn : n.length = 7) (hs : n.sum ≤ m) :
    consistent m (Wof n) = true := by
  simp only [consistent, sum_Wof n hn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  refine ⟨⟨by omega, by omega⟩, fun k hk => ?_⟩
  rw [psum_Wof n hn hk]
  constructor <;> omega

/-! ### Patterns and combinations -/

variable {m k : ℕ}


/-- `0` or `1` in `𝔽₂` from bit `k` of `c`. -/
def bitz (c k : ℕ) : ZMod 2 := if c.testBit k then 1 else 0

/-- The pattern of coordinate `i`, encoded in `[0, 8)`. -/
def pattern (w : Fin 3 → Fin m → ZMod 2) (i : Fin m) : ℕ :=
  (w 0 i).val + 2 * (w 1 i).val + 4 * (w 2 i).val

/-- The combination `∑ cₖ wₖ`. -/
def combination (w : Fin 3 → Fin m → ZMod 2) (c : ℕ) : Fin m → ZMod 2 :=
  fun i => bitz c 0 * w 0 i + bitz c 1 * w 1 i + bitz c 2 * w 2 i

theorem pattern_lt (w : Fin 3 → Fin m → ZMod 2) (i : Fin m) : pattern w i < 8 := by
  unfold pattern
  have h0 := (w 0 i).isLt; have h1 := (w 1 i).isLt; have h2 := (w 2 i).isLt
  simp only [ZMod.val] at h0 h1 h2 ⊢
  omega

theorem coord_iff : ∀ a b d : ZMod 2, ∀ c : Fin 8,
    (bitz c 0 * a + bitz c 1 * b + bitz c 2 * d ≠ 0 ↔
    odot c (a.val + 2 * b.val + 4 * d.val) = true) := by
  decide

theorem combination_ne_zero_iff (w : Fin 3 → Fin m → ZMod 2) {c : ℕ} (hc : c < 8) (i : Fin m) :
    combination w c i ≠ 0 ↔ odot c (pattern w i) = true :=
  coord_iff (w 0 i) (w 1 i) (w 2 i) ⟨c, hc⟩

/-- The counts of the nonzero patterns. -/
def count (w : Fin 3 → Fin m → ZMod 2) : List ℕ :=
  (List.range 7).map fun k => (Finset.univ.filter fun i => pattern w i = k + 1).card

theorem count_length (w : Fin 3 → Fin m → ZMod 2) : (count w).length = 7 := by simp [count]

theorem count_getD (w : Fin 3 → Fin m → ZMod 2) {k : ℕ} (hk : k < 7) :
    (count w).getD k 0 = (Finset.univ.filter fun i => pattern w i = k + 1).card := by
  simp [count, List.getD_eq_getElem?_getD, hk]

theorem odot_zero (c : ℕ) : odot c 0 = false := by simp [odot]

/-- Coordinates counted by pattern: `#{i : f (pattern i)} = ∑_{t < 8} [f t] #{i : pattern i = t}`.
-/
theorem card_filter_pattern (w : Fin 3 → Fin m → ZMod 2) (f : ℕ → Bool) :
    (Finset.univ.filter fun i => f (pattern w i) = true).card =
      ∑ t ∈ Finset.range 8, if f t = true then
      (Finset.univ.filter fun i => pattern w i = t).card else 0 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := pattern w) (t := Finset.range 8)
    (fun i _ => Finset.mem_range.mpr (pattern_lt w i))]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨h' ▸ h, h'⟩
  · rw [Finset.card_eq_zero]; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
    intro h1 h2; rw [h2] at h1; exact h h1

theorem weight_combination (w : Fin 3 → Fin m → ZMod 2) {c : ℕ} (hc : c < 8) :
    weight (combination w c) = wtc (count w) c := by
  classical
  have h1 : weight (combination w c) = (Finset.univ.filter fun i => odot c (pattern w i) =
      true).card := by
    unfold weight; congr 1; ext i; simp [combination_ne_zero_iff w hc]
  rw [h1, card_filter_pattern w (odot c)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, odot_zero, wtc,
    show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.map, List.sum_cons, List.sum_nil,
    count_getD w (show 0 < 7 by norm_num), count_getD w (show 1 < 7 by norm_num),
    count_getD w (show 2 < 7 by norm_num), count_getD w (show 3 < 7 by norm_num),
    count_getD w (show 4 < 7 by norm_num), count_getD w (show 5 < 7 by norm_num),
    count_getD w (show 6 < 7 by norm_num)]
  simp [add_assoc]

/-! ### Three independent words -/

theorem zero_mem_annihilator (X : Matrix (Fin m) (Fin k) ℤ) : (0 : Fin m → ZMod 2) ∈
    annihilator X := by
  simp [mem_annihilator]

theorem smul_mem_annihilator {X : Matrix (Fin m) (Fin k) ℤ} {u : Fin m → ZMod 2}
    (hu : u ∈ annihilator X) (a : ZMod 2) :
    (fun i => a * u i) ∈ annihilator X := by
  rw [mem_annihilator] at hu ⊢
  intro j
  simp only [mul_assoc, ← Finset.mul_sum, hu j, mul_zero]

theorem combination_mem_annihilator {X : Matrix (Fin m) (Fin k) ℤ} {w : Fin 3 → Fin m → ZMod 2}
    (hw : ∀ k, w k ∈ annihilator X)
    (c : ℕ) : combination w c ∈ annihilator X :=
  add_mem_annihilator (add_mem_annihilator (smul_mem_annihilator (hw 0) _)
      (smul_mem_annihilator (hw 1) _)) (smul_mem_annihilator (hw 2) _)

theorem add_eq_zero_iff2 {u v : Fin m → ZMod 2} : u + v = 0 ↔ u = v := by
  constructor
  · intro h; funext i; have := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at this
    rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (v i) with h2 | h2 <;> simp_all
  · rintro rfl; funext i; simp only [Pi.add_apply, Pi.zero_apply]
    rcases zmod2_cases (u i) with h1 | h1 <;> simp [h1]; decide

/-- Three words of the annihilator whose seven nonzero combinations are nonzero. -/
theorem exists_indep (X : Matrix (Fin m) (Fin k) ℤ) (h8 : 8 ≤ (annihilator X).card) :
    ∃ w : Fin 3 → Fin m → ZMod 2, (∀ k, w k ∈ annihilator X) ∧ ∀ c,
    0 < c → c < 8 → combination w c ≠ 0 := by
  classical
  obtain ⟨w₀, hw₀, h₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {0}) (t := annihilator X) (by simp; omega)
  obtain ⟨w₁, hw₁, h₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {0, w₀}) (t := annihilator X) (lt_of_le_of_lt (Finset.card_le_two) (by omega))
  obtain ⟨w₂, hw₂, h₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {0, w₀, w₁, w₀ + w₁}) (t := annihilator X)
    (lt_of_le_of_lt (Finset.card_le_four) (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h₀ h₁ h₂
  refine ⟨![w₀, w₁, w₂], fun k => by fin_cases k <;> assumption, fun c hc0 hc8 => ?_⟩
  have e : ∀ c' : Fin 8, combination ![w₀, w₁, w₂] c' =
      bitz c' 0 • w₀ + bitz c' 1 • w₁ + bitz c' 2 • w₂ := by
    intro c'; funext i; simp [combination, smul_eq_mul]
  obtain ⟨c, rfl⟩ : ∃ c' : Fin 8, (c' : ℕ) = c := ⟨⟨c, hc8⟩, rfl⟩
  rw [e c]
  fin_cases c
  · exact absurd hc0 (by decide)
  all_goals simp only [bitz, Nat.testBit, Nat.reduceShiftRight, Nat.reduceBneDiff,
    Nat.one_and_eq_mod_two,
    Nat.reduceMod, ne_eq, Bool.false_eq_true, ↓reduceIte, one_smul, zero_smul, add_zero, zero_add]
  all_goals first
    | exact h₀ | exact h₁.1 | exact h₂.1
    | (rw [add_eq_zero_iff2]; first
        | exact fun h => h₁.2 h.symm | exact fun h => h₂.2.1 h.symm
        | exact fun h => h₂.2.2.1 h.symm | exact fun h => h₂.2.2.2 h.symm)

/-- The counts of the nonzero patterns add up to at most `m`. -/
theorem count_sum (w : Fin 3 → Fin m → ZMod 2) : (count w).sum ≤ m := by
  classical
  have h := card_filter_pattern w (fun t => decide (0 < t))
  have e : (count w).sum = ∑ t ∈ Finset.range 8,
      if decide (0 < t) = true then (Finset.univ.filter fun i => pattern w i = t).card else 0 := by
    simp [count, Finset.sum_range_succ, show List.range 7 =
        [0, 1, 2, 3, 4, 5, 6] from rfl, add_assoc]
  rw [e, ← h]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **A word of weight outside `V`**, nonzero, in the annihilator modulo 2 of `X : ℤ^{m×k}`, if the
annihilator has at least 8 elements and the check `Check m V` holds. -/
theorem exists_weight_not_mem (X : Matrix (Fin m) (Fin k) ℤ)
    (h8 : 8 ≤ (annihilator X).card) {V : List ℕ}
    (hV : Check m V) : ∃ v ∈ annihilator X, 0 < weight v ∧ weight v ∉ V := by
  classical
  obtain ⟨w, hw, hind⟩ := exists_indep X h8
  by_contra hcon
  push Not at hcon
  have hV' : ∀ x ∈ Wof (count w), x ∈ V := by
    simp only [Wof, List.mem_map, List.mem_range]
    rintro x ⟨k, hk, rfl⟩
    have hc8 : k + 1 < 8 := by omega
    rw [← weight_combination w hc8]
    have hpos : 0 < weight (combination w (k + 1)) := by
      obtain ⟨i, hi⟩ : ∃ i, combination w (k + 1) i ≠ 0 := by
        by_contra h; push Not at h; exact hind (k + 1) (by omega) hc8 (funext h)
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact hcon _ (combination_mem_annihilator hw (k + 1)) hpos
  have h1 := not_consistent hV (Wof (count w)) (by simp [Wof]) hV'
  have h2 := consistent_Wof (count w) (count_length w) (count_sum w)
  rw [h1] at h2; exact absurd h2 (by decide)

theorem weight_le (v : Fin m → ZMod 2) : weight v ≤ m := by
  unfold weight; exact (Finset.card_filter_le _ _).trans (by simp)

/-- **A word of weight 3 to 9** in the annihilator modulo 2 of a matrix `ℤ^{11×8}`. -/
theorem exists_weight_three_nine (X : Matrix (Fin 11) (Fin 8) ℤ) : ∃ v ∈ annihilator X,
    3 ≤ weight v ∧ weight v ≤ 9 := by
  obtain ⟨v, hv, h0, hV⟩ := exists_weight_not_mem X (by simpa using card_annihilator X) check11
  have := weight_le v
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hV
  exact ⟨v, hv, by omega, by omega⟩

/-- **A word of weight 2 to 6** in the annihilator modulo 2 of a matrix `ℤ^{10×7}`. -/
theorem exists_weight_two_six (X : Matrix (Fin 10) (Fin 7) ℤ) : ∃ v ∈ annihilator X,
    2 ≤ weight v ∧ weight v ≤ 6 := by
  obtain ⟨v, hv, h0, hV⟩ := exists_weight_not_mem X (by simpa using card_annihilator X) check10
  have := weight_le v
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hV
  exact ⟨v, hv, by omega, by omega⟩

end KimKimOh.Classification.Sufficiency8
