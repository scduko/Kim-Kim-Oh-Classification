import KimKimOh.Genus.Pieces

/-!
# Witnesses for `A₂ ⊥ I_k`

The analogue of `Pieces.Witness` for `A₂ ⊥ I_k` (`k + 2` rows). `A₂ ⊥ I_k` is the sublattice of
`I_{k+3}` of the vectors whose first three coordinates add up to zero, with basis
`e₀ − e₁, e₁ − e₂, e₃, …, e_{k+2}` (the columns of `nB k`; its Gram matrix is `dB k = nBᵀ nB`). So a
witness for `I_{k+3}` whose first three rows add up to zero is one for `A₂ ⊥ I_k` (`checkOneB`: the
check of `Pieces.checkOne` and the zero sums, `WitnessB.locallyRepresents`), and the covering by
block sums gives the representations over `ℤ₂` (`represents_two_of_goodB`).
-/

open Matrix

namespace KimKimOh.Pieces

open Local LocalRank3 TwoAdic NAry TwoAdicN

/-- The basis `e₀ − e₁, e₁ − e₂, e₃, …, e_{k+2}` of `A₂ ⊥ I_k ⊂ I_{k+3}`. -/
def nB (k : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 2)) ℤ :=
  Matrix.of fun a b =>
    if (b : ℕ) = 0 then (if (a : ℕ) = 0 then 1 else if (a : ℕ) = 1 then -1 else 0)
    else if (b : ℕ) = 1 then (if (a : ℕ) = 1 then 1 else if (a : ℕ) = 2 then -1 else 0)
    else if (a : ℕ) = (b : ℕ) + 1 then 1 else 0

/-- `A₂ ⊥ I_k` as a matrix. -/
def dB (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := (nB k)ᵀ * nB k

/-- `WitnessB k c l`: a witness for `I_{k+3}` with first three rows adding up to zero, so that
`A₂ ⊥ I_k` represents `c² · fm l` exactly. -/
def WitnessB (k : ℕ) (c : ℤ) (l : List ℕ) : Prop :=
  ∃ X : ℕ → ℕ → ℤ, (∀ i, X 0 i + X 1 i + X 2 i = 0) ∧ ∀ i j, i < rank l → j < rank l →
    ∑ a ∈ Finset.range (k + 3), X a i * X a j = c * c * entry l i j

theorem WitnessB.perm {k : ℕ} {c : ℤ} {l l' : List ℕ} (h : WitnessB k c l) (hp : l.Perm l') :
    WitnessB k c l' := by
  obtain ⟨X, h0, hX⟩ := h
  obtain ⟨σ, hσ, he⟩ := subE_of_perm hp
  exact ⟨fun a i => X a (σ i), fun i => h0 (σ i), fun i j hi hj => by
    rw [hX _ _ (hσ i hi) (hσ j hj), he i j hi hj]⟩

/-- The coordinates in the basis `nB k` of a vector of `I_{k+3}` whose first three coordinates add
up to zero. -/
def coordB (X : ℕ → ℕ → ℤ) (a i : ℕ) : ℤ :=
  if a = 0 then X 0 i else if a = 1 then -X 2 i else X (a + 1) i

theorem nB_zero (k : ℕ) (a : Fin (k + 3)) :
    nB k a 0 = if (a : ℕ) = 0 then 1 else if (a : ℕ) = 1 then -1 else 0 := by
  simp [nB]

theorem nB_one (k : ℕ) (a : Fin (k + 3)) :
    nB k a 1 = if (a : ℕ) = 1 then 1 else if (a : ℕ) = 2 then -1 else 0 := by
  simp [nB]

theorem nB_succ_succ (k : ℕ) (a : Fin (k + 3)) (b : Fin k) :
    nB k a b.succ.succ = if (a : ℕ) = (b : ℕ) + 3 then 1 else 0 := by
  simp [nB, Fin.val_succ]

theorem nB_mul_coordB {k n : ℕ} (X : ℕ → ℕ → ℤ) (h0 : ∀ i, X 0 i + X 1 i + X 2 i = 0)
    (a : Fin (k + 3)) (i : Fin n) :
    (nB k * Matrix.of fun (b : Fin (k + 2)) (i : Fin n) => coordB X b i) a i = X a i := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [of_apply, Fin.succ_zero_eq_one, nB_zero, nB_one, nB_succ_succ,
    Fin.val_succ, Fin.val_zero,
    Fin.val_one]
  have hrest : ∑ b : Fin k, (if (a : ℕ) = (b : ℕ) + 3 then (1 : ℤ) else 0) *
      coordB X ((b : ℕ) + 1 + 1) i =
      if 3 ≤ (a : ℕ) then X a i else 0 := by
    by_cases ha : 3 ≤ (a : ℕ)
    · rw [Finset.sum_eq_single ⟨(a : ℕ) - 3, by omega⟩]
      · simp only [Nat.sub_add_cancel ha, ↓reduceIte, one_mul, coordB,
          show (a : ℕ) - 3 + 1 + 1 ≠ 0 by omega, show (a : ℕ) - 3 + 1 + 1 ≠ 1 by omega]
        omega
      · intro b _ hb
        have : (a : ℕ) ≠ (b : ℕ) + 3 := fun h => hb (Fin.ext (by simp; omega))
        simp [this]
      · simp
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : (a : ℕ) ≠ (b : ℕ) + 3 := by omega
      simp [this]
  rw [hrest]
  have := h0 i
  rcases (show (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ (a : ℕ) = 2 ∨ 3 ≤ (a : ℕ) by omega)
      with ha | ha | ha | ha
  · simp [ha, coordB]
  · simp [ha, coordB]; linarith
  · simp [ha, coordB]
  · simp [show (a : ℕ) ≠ 0 by omega, show (a : ℕ) ≠ 1 by omega, show (a : ℕ) ≠ 2 by omega, ha]

/-- A witness with `c` odd gives a representation over `ℤ₂`. -/
theorem WitnessB.locallyRepresents {k : ℕ} {c : ℤ} {l : List ℕ} (h : WitnessB k c l)
    (hc : ¬ (2 : ℤ) ∣ c) :
    LocallyRepresents (dB k) (fm (rank l) l) 2 := by
  obtain ⟨X, h0, hX⟩ := h
  set n := rank l
  set Y : Matrix (Fin (k + 2)) (Fin n) ℤ := Matrix.of fun b i => coordB X b i
  have h1 : LocallyRepresents (dB k) ((c * c) • fm n l) 2 := by
    refine locallyRepresents_of_eq Y ?_ 2
    have hNY : nB k * Y = Matrix.of fun (a : Fin (k + 3)) (i : Fin n) => X a i := by
      ext a i; rw [nB_mul_coordB X h0 a i]; rfl
    have hY : Yᵀ * dB k * Y = (nB k * Y)ᵀ * (nB k * Y) := by
      rw [dB, transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hY, hNY]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.smul_apply, fm, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun a => X a i * X a j) (k + 3)]
    exact hX i j i.isLt j.isLt
  have h2 : LocallyRepresents ((c * c) • fm n l) (fm n l) 2 := by
    refine locallyRepresents_conj Nat.prime_two (c • (1 : Matrix (Fin n) (Fin n) ℤ)) ?_ ?_
    · rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
    · rw [det_smul, det_one, mul_one]; exact not_two_dvd_pow hc _
  exact h1.trans h2

/-- The check of one packed witness for `I_{k+3}` whose first three rows add up to zero (the stored
entries are shifted by `off`). -/
def checkOneB (B off n k : ℕ) (l : List ℕ) (x : ℕ) : Bool :=
  checkOne B off n (k + 3) l x &&
    (match digits B (n * (k + 3) + 1) x with
     | _ :: e => (splitN (k + 3) n e).all fun u => u.getD 0 0 + u.getD 1 0 + u.getD 2 0 == 3 * off
     | [] => false)

/-- `l` has a witness in `A₂ ⊥ I_k` with an odd scale. -/
def GoodB (k : ℕ) (l : List ℕ) : Prop := ∃ c : ℤ, ¬ (2 : ℤ) ∣ c ∧ WitnessB k c l

theorem good_of_checkOneB {B off n k : ℕ} {l : List ℕ} {x : ℕ}
    (h : checkOneB B off n k l x = true) :
    GoodB k l := by
  simp only [checkOneB, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold checkOne at h1
  obtain ⟨c, e, hd⟩ : ∃ c e, digits B (n * (k + 3) + 1) x = c :: e := by
    cases hx : digits B (n * (k + 3) + 1) x with
    | nil => simpa using congrArg List.length hx |>.symm.trans (length_digits B _ x) |>.symm
    | cons c e => exact ⟨c, e, rfl⟩
  rw [hd] at h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1 h2
  obtain ⟨⟨hr, hc⟩, hg⟩ := h1
  have he : e.length = n * (k + 3) := by
    have := length_digits B (n * (k + 3) + 1) x; rw [hd] at this; simpa using this
  set cols := splitN (k + 3) n e
  have hlen : cols.length = n := length_splitN (k + 3) n e
  have hcol : ∀ u ∈ cols, u.length = k + 3 := length_mem_splitN (k + 3) n e he
  set Y : ℕ → ℕ → ℤ := fun a i => ((cols.getD i []).getD a 0 : ℤ) - off
  have hY : ∀ i j, i < rank l → j < rank l →
      ∑ a ∈ Finset.range (k + 3), Y a i * Y a j = c * c * entry l i j := by
    have key : ∀ i j, i ≤ j → j < rank l →
        ∑ a ∈ Finset.range (k + 3), Y a i * Y a j = c * c * entry l i j := by
      intro i j hij hj
      have hj' : j < cols.length := by omega
      have hi' : i < cols.length := by omega
      have g := gramN_spec cols 0 hg i j hij hj'
      simp only [zero_add] at g
      have g' : (dotN cols[i] cols[j] : ℤ) + (k + 3 : ℕ) * off * off =
          c * c * entry l i j + off * ((sumN cols[i] : ℤ) + sumN cols[j]) := by
        have := congrArg (fun t : ℕ => (t : ℤ)) g
        push_cast at this ⊢
        rwa [Int.toNat_of_nonneg (entry_nonneg l i j)] at this
      rw [dotN_eq_sum _ _ (k + 3) (hcol _ (List.getElem_mem hi')) (hcol _ (List.getElem_mem hj')),
        sumN_eq_sum _ (k + 3) (hcol _ (List.getElem_mem hi')),
        sumN_eq_sum _ (k + 3) (hcol _ (List.getElem_mem hj'))] at g'
      have e1 : cols.getD i [] = cols[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      have e2 : cols.getD j [] = cols[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      simp only [Y, e1, e2]
      have expand : ∑ a ∈ Finset.range (k + 3),
          (((cols[i]).getD a 0 : ℤ) - off) * (((cols[j]).getD a 0 : ℤ) - off) =
          ∑ a ∈ Finset.range (k + 3), ((cols[i]).getD a 0 : ℤ) * (cols[j]).getD a 0 -
            off * (∑ a ∈ Finset.range (k + 3), ((cols[i]).getD a 0 : ℤ) +
              ∑ a ∈ Finset.range (k + 3),
              ((cols[j]).getD a 0 : ℤ)) + ((k + 3 : ℕ) : ℤ) * off * off := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [expand]; linarith
    intro i j hi hj
    rcases le_total i j with hij | hij
    · exact key i j hij hj
    · rw [entry_symm]; simpa only [mul_comm] using key j i hij hi
  -- the zero sums (for `i ≥ rank l` the column is empty and the entries are `-off`, so set `X = 0`)
  refine ⟨c, by omega, fun a i => if i < rank l then Y a i else 0, fun i => ?_, fun i j hi hj => ?_⟩
  · by_cases hi : i < rank l
    · have hi' : i < cols.length := by omega
      have h3 : ((cols[i].getD 0 0 : ℕ) : ℤ) + (cols[i].getD 1 0 : ℕ) +
          (cols[i].getD 2 0 : ℕ) = 3 * off := by
        exact_mod_cast h2 _ (List.getElem_mem hi')
      have e1 : cols.getD i [] = cols[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      simp only [hi, ↓reduceIte, Y, e1]
      linarith
    · simp [hi]
  · simp only [hi, hj, ↓reduceIte]
    exact hY i j hi hj

/-- The check of a table of packed witnesses for the lists `ls`, in order. -/
def checkB (B off n k : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | l :: ls, x :: xs => checkOneB B off n k l x && checkB B off n k ls xs
  | _ :: _, [] => false

theorem good_of_checkB {B off n k : ℕ} : ∀ {ls : List (List ℕ)} {xs : List ℕ},
    checkB B off n k ls xs = true →
    ∀ l ∈ ls, GoodB k l
  | [], _, _, l, hl => by simp at hl
  | _ :: _, [], h, _, _ => by simp [checkB] at h
  | l' :: ls, x :: xs, h, l, hl => by
    simp only [checkB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hl with rfl | hl
    · exact good_of_checkOneB h.1
    · exact good_of_checkB h.2 l hl

theorem goodB_leaf {B off n k f lo r : ℕ} {pre : List ℕ} {xs : List ℕ}
    (h : checkB B off n k ((generate f lo r).map (pre ++ ·)) xs = true) : ∀ t ∈ generate f lo r,
    GoodB k (pre ++ t) :=
  fun _ ht => good_of_checkB h _ (List.mem_map_of_mem ht)

theorem goodB_node {k f lo r : ℕ} {pre : List ℕ}
    (h : ∀ p, lo ≤ p → p < 12 → pieceRank p ≤ r + 1 → ∀ t ∈ generate f p (r + 1 - pieceRank p),
    GoodB k (pre ++ p :: t)) :
    ∀ t ∈ generate (f + 1) lo (r + 1), GoodB k (pre ++ t) := by
  intro _ ht
  simp only [generate, List.mem_flatMap, List.mem_range'] at ht
  obtain ⟨p, ⟨i, hi, rfl⟩, hp⟩ := ht
  split_ifs at hp with hr
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hp
    exact h _ (by omega) (by omega) hr t' ht'
  · simp at hp

/-- **`A₂ ⊥ I_k` represents every form of rank `n` over `ℤ₂`**, from a tree of checks. -/
theorem represents_two_of_goodB {n k : ℕ} (h : ∀ t ∈ generate n 0 n, GoodB k ([] ++ t))
    (T : Matrix (Fin n) (Fin n) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) :
    LocallyRepresents (dB k) T 2 := by
  obtain ⟨F, ⟨l, hl, hr, rfl⟩, hFT⟩ := covers_fm n T hT hdet
  set l' := l.insertionSort (· ≤ ·)
  have hp : l'.Perm l := List.perm_insertionSort _ l
  obtain ⟨c, hc, hw⟩ := h l' (mem_generate l' n 0 n (List.pairwise_insertionSort _ l)
    (fun q hq => ⟨Nat.zero_le _, hl q (hp.subset hq)⟩) ((rank_perm hp).trans hr) le_rfl)
  have := (hw.perm hp).locallyRepresents hc
  subst hr
  exact this.trans hFT

end KimKimOh.Pieces
