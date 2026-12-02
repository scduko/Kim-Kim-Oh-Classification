import KimKimOh.Genus.Pieces

/-!
# Witnesses for diagonal lattices `diag(1, …, 1, 2)`

The analogue of `Pieces.Witness` for the lattice `I_k ⊥ ⟨2⟩ = diag(1, …, 1, 2)` (`k + 1` rows):
`WitnessA k c l` says that `I_k ⊥ ⟨2⟩` represents `c² · fm l`. A witness for `I_{k+2}` whose last
two rows agree is one for `I_k ⊥ ⟨2⟩` (`checkOneA`: the check of `Pieces.checkOne` and the equality
of the last two rows), and the covering by block sums gives the representations over `ℤ₂`
(`represents_two_of_goodA`).
-/

open Matrix

namespace KimKimOh.Pieces

open Local LocalRank3 TwoAdic NAry TwoAdicN

/-- The weights of `I_k ⊥ ⟨2⟩`. -/
def wA (k a : ℕ) : ℤ := if a = k then 2 else 1

/-- `WitnessA k c l`: `I_k ⊥ ⟨2⟩` represents `c² · fm l` exactly. -/
def WitnessA (k : ℕ) (c : ℤ) (l : List ℕ) : Prop :=
  ∃ X : ℕ → ℕ → ℤ, ∀ i j, i < rank l → j < rank l →
    ∑ a ∈ Finset.range (k + 1), wA k a * X a i * X a j = c * c * entry l i j

theorem WitnessA.perm {k : ℕ} {c : ℤ} {l l' : List ℕ} (h : WitnessA k c l) (hp : l.Perm l') :
    WitnessA k c l' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨σ, hσ, he⟩ := subE_of_perm hp
  exact ⟨fun a i => X a (σ i), fun i j hi hj => by rw [hX _ _ (hσ i hi) (hσ j hj), he i j hi hj]⟩

/-- `I_k ⊥ ⟨2⟩` as a matrix. -/
def dA (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := diagonal fun a => wA k a

/-- A witness with `c` odd gives a representation over `ℤ₂`. -/
theorem WitnessA.locallyRepresents {k : ℕ} {c : ℤ} {l : List ℕ} (h : WitnessA k c l)
    (hc : ¬ (2 : ℤ) ∣ c) :
    LocallyRepresents (dA k) (fm (rank l) l) 2 := by
  obtain ⟨X, hX⟩ := h
  set n := rank l
  have h1 : LocallyRepresents (dA k) ((c * c) • fm n l) 2 := by
    refine locallyRepresents_of_eq (Matrix.of fun (a : Fin (k + 1)) (i : Fin n) => X a i) ?_ 2
    ext i j
    rw [Matrix.mul_apply]
    simp only [dA, Matrix.mul_diagonal, transpose_apply, of_apply, Matrix.smul_apply,
        fm, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun a => X a i * wA k a * X a j) (k + 1), ← hX i j i.isLt j.isLt]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : LocallyRepresents ((c * c) • fm n l) (fm n l) 2 := by
    refine locallyRepresents_conj Nat.prime_two (c • (1 : Matrix (Fin n) (Fin n) ℤ)) ?_ ?_
    · rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
    · rw [det_smul, det_one, mul_one]; exact not_two_dvd_pow hc _
  exact h1.trans h2

/-- The check of one packed witness for `I_{k+2}` whose last two rows agree. -/
def checkOneA (B off n k : ℕ) (l : List ℕ) (x : ℕ) : Bool :=
  checkOne B off n (k + 2) l x &&
    (match digits B (n * (k + 2) + 1) x with
     | _ :: e => (splitN (k + 2) n e).all fun u => u.getD k 0 == u.getD (k + 1) 0
     | [] => false)

/-- `l` has a witness in `I_k ⊥ ⟨2⟩` with an odd scale. -/
def GoodA (k : ℕ) (l : List ℕ) : Prop := ∃ c : ℤ, ¬ (2 : ℤ) ∣ c ∧ WitnessA k c l

theorem good_of_checkOneA {B off n k : ℕ} {l : List ℕ} {x : ℕ}
    (h : checkOneA B off n k l x = true) :
    GoodA k l := by
  simp only [checkOneA, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold checkOne at h1
  obtain ⟨c, e, hd⟩ : ∃ c e, digits B (n * (k + 2) + 1) x = c :: e := by
    cases hx : digits B (n * (k + 2) + 1) x with
    | nil => simpa using congrArg List.length hx |>.symm.trans (length_digits B _ x) |>.symm
    | cons c e => exact ⟨c, e, rfl⟩
  rw [hd] at h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1 h2
  obtain ⟨⟨hr, hc⟩, hg⟩ := h1
  have he : e.length = n * (k + 2) := by
    have := length_digits B (n * (k + 2) + 1) x; rw [hd] at this; simpa using this
  set cols := splitN (k + 2) n e
  have hlen : cols.length = n := length_splitN (k + 2) n e
  have hcol : ∀ u ∈ cols, u.length = k + 2 := length_mem_splitN (k + 2) n e he
  set Y : ℕ → ℕ → ℤ := fun a i => ((cols.getD i []).getD a 0 : ℤ) - off
  have hY : ∀ i j, i < rank l → j < rank l → ∑ a ∈ Finset.range (k + 2),
      Y a i * Y a j = c * c * entry l i j := by
    intro i j hi hj
    -- the gram check of `Pieces`, as in `good_of_checkOne`
    have key : ∀ i j, i ≤ j → j < rank l →
        ∑ a ∈ Finset.range (k + 2), Y a i * Y a j = c * c * entry l i j := by
      intro i j hij hj
      have hj' : j < cols.length := by omega
      have hi' : i < cols.length := by omega
      have g := gramN_spec cols 0 hg i j hij hj'
      simp only [zero_add] at g
      have g' : (dotN cols[i] cols[j] : ℤ) + (k + 2 : ℕ) * off * off =
          c * c * entry l i j + off * ((sumN cols[i] : ℤ) + sumN cols[j]) := by
        have := congrArg (fun t : ℕ => (t : ℤ)) g
        push_cast at this ⊢
        rwa [Int.toNat_of_nonneg (entry_nonneg l i j)] at this
      rw [dotN_eq_sum _ _ (k + 2) (hcol _ (List.getElem_mem hi')) (hcol _ (List.getElem_mem hj')),
        sumN_eq_sum _ (k + 2) (hcol _ (List.getElem_mem hi')),
        sumN_eq_sum _ (k + 2) (hcol _ (List.getElem_mem hj'))] at g'
      have e1 : cols.getD i [] = cols[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      have e2 : cols.getD j [] = cols[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      simp only [Y, e1, e2]
      have expand : ∑ a ∈ Finset.range (k + 2),
          (((cols[i]).getD a 0 : ℤ) - off) * (((cols[j]).getD a 0 : ℤ) - off) =
          ∑ a ∈ Finset.range (k + 2), ((cols[i]).getD a 0 : ℤ) * (cols[j]).getD a 0 -
            off * (∑ a ∈ Finset.range (k + 2), ((cols[i]).getD a 0 : ℤ) +
              ∑ a ∈ Finset.range (k + 2),
              ((cols[j]).getD a 0 : ℤ)) + ((k + 2 : ℕ) : ℤ) * off * off := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [expand]; linarith
    rcases le_total i j with hij | hij
    · exact key i j hij hj
    · rw [entry_symm]; simpa only [mul_comm] using key j i hij hi
  have hpair : ∀ i, i < rank l → Y k i = Y (k + 1) i := by
    intro i hi
    have hi' : i < cols.length := by omega
    have := h2 _ (List.getElem_mem hi')
    simp only [Y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        Option.getD_some] at this ⊢
    rw [this]
  refine ⟨c, by omega, Y, fun i j hi hj => ?_⟩
  rw [← hY i j hi hj, Finset.sum_range_succ (fun a => Y a i * Y a j) (k + 1), Finset.sum_range_succ,
    Finset.sum_range_succ, hpair i hi, hpair j hj]
  have : ∀ a ∈ Finset.range k, wA k a * Y a i * Y a j = Y a i * Y a j := fun a ha => by
    simp [wA, Nat.ne_of_lt (Finset.mem_range.mp ha)]
  rw [Finset.sum_congr rfl this]
  simp [wA]; ring

/-- The check of a table of packed witnesses for the lists `ls`, in order. -/
def checkA (B off n k : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | l :: ls, x :: xs => checkOneA B off n k l x && checkA B off n k ls xs
  | _ :: _, [] => false

theorem good_of_checkA {B off n k : ℕ} : ∀ {ls : List (List ℕ)} {xs : List ℕ},
    checkA B off n k ls xs = true →
    ∀ l ∈ ls, GoodA k l
  | [], _, _, l, hl => by simp at hl
  | _ :: _, [], h, _, _ => by simp [checkA] at h
  | l' :: ls, x :: xs, h, l, hl => by
    simp only [checkA, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hl with rfl | hl
    · exact good_of_checkOneA h.1
    · exact good_of_checkA h.2 l hl

theorem goodA_leaf {B off n k f lo r : ℕ} {pre : List ℕ} {xs : List ℕ}
    (h : checkA B off n k ((generate f lo r).map (pre ++ ·)) xs = true) : ∀ t ∈ generate f lo r,
    GoodA k (pre ++ t) :=
  fun _ ht => good_of_checkA h _ (List.mem_map_of_mem ht)

theorem goodA_node {k f lo r : ℕ} {pre : List ℕ}
    (h : ∀ p, lo ≤ p → p < 12 → pieceRank p ≤ r + 1 → ∀ t ∈ generate f p (r + 1 - pieceRank p),
    GoodA k (pre ++ p :: t)) :
    ∀ t ∈ generate (f + 1) lo (r + 1), GoodA k (pre ++ t) := by
  intro _ ht
  simp only [generate, List.mem_flatMap, List.mem_range'] at ht
  obtain ⟨p, ⟨i, hi, rfl⟩, hp⟩ := ht
  split_ifs at hp with hr
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hp
    exact h _ (by omega) (by omega) hr t' ht'
  · simp at hp

/-- **`I_k ⊥ ⟨2⟩` represents every form of rank `n` over `ℤ₂`**, from a tree of checks. -/
theorem represents_two_of_goodA {n k : ℕ} (h : ∀ t ∈ generate n 0 n, GoodA k ([] ++ t))
    (T : Matrix (Fin n) (Fin n) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) :
    LocallyRepresents (dA k) T 2 := by
  obtain ⟨F, ⟨l, hl, hr, rfl⟩, hFT⟩ := covers_fm n T hT hdet
  set l' := l.insertionSort (· ≤ ·)
  have hp : l'.Perm l := List.perm_insertionSort _ l
  obtain ⟨c, hc, hw⟩ := h l' (mem_generate l' n 0 n (List.pairwise_insertionSort _ l)
    (fun q hq => ⟨Nat.zero_le _, hl q (hp.subset hq)⟩) ((rank_perm hp).trans hr) le_rfl)
  have := (hw.perm hp).locallyRepresents hc
  subst hr
  exact this.trans hFT

end KimKimOh.Pieces
