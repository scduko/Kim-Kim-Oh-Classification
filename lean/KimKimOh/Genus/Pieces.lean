import KimKimOh.Genus.TwoAdicN

/-!
# Block sums of 2-adic pieces

A *piece* is a code `p < 12`: for `p < 8` the unit `⟨c⟩`, `c = U8[p]`, and for `8 ≤ p` the block
`Block[p - 8]`. `entry l i j` is entry `(i, j)` of the block sum of the pieces `l`, and `fm n l` its
matrix, of size `n = rank l`.

* **Covering** (`covers_fm`): the block sums of rank `n` cover the forms of rank `n` over `ℤ₂`. By
  `covers_step`, since `⟨c⟩ ⊥ F` and `E ⊥ F` are block sums and `2 F` is represented by the block
  sum of the halves of the pieces (`hcode`, `represents_double`). Unlike `NF6`, no tables are
  needed.
* **Witnesses** (`Witness k c l`): `I_k` represents `c² · fm l` exactly. Witnesses add
  (`Witness.append`), grow with `k` (`Witness.mono`), and are invariant under permutations of the
  pieces (`Witness.perm`).
* **Enumeration** (`generate`): the sorted lists of pieces of a given rank; every block sum is a
  permutation of one of them (`mem_generate`).
-/

open Matrix

namespace KimKimOh.Pieces

open Local LocalRank2 LocalRank3 TwoAdic NAry TwoAdicN

/-- The blocks: `(2, 1, 2)` and `(2, 1, 4)` (even unimodular) and their doubles. -/
def Block : List (ℤ × ℤ × ℤ) := [(2, 1, 2), (2, 1, 4), (4, 2, 4), (4, 2, 8)]

/-- The rank of a piece. -/
def pieceRank (p : ℕ) : ℕ := if p < 8 then 1 else 2

theorem pieceRank_pos (p : ℕ) : 0 < pieceRank p := by unfold pieceRank; split_ifs <;> omega

/-- Entry `(i, j)` of piece `p`, for `i, j < pieceRank p`. -/
def pe (p i j : ℕ) : ℤ :=
  if p < 8 then U8.getD p 0
  else if i = 0 ∧ j = 0 then (Block.getD (p - 8) (0, 0, 0)).1
  else if i = 1 ∧ j = 1 then (Block.getD (p - 8) (0, 0, 0)).2.2
  else (Block.getD (p - 8) (0, 0, 0)).2.1

theorem pe_symm (p i j : ℕ) : pe p i j = pe p j i := by
  unfold pe; split_ifs <;> first | rfl | omega

/-- The rank of a block sum. -/
def rank : List ℕ → ℕ
  | [] => 0
  | p :: l => pieceRank p + rank l

/-- Entry `(i, j)` of the block sum of `l`. -/
def entry : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p :: l, i, j =>
    if i < pieceRank p then (if j < pieceRank p then pe p i j else 0)
    else if j < pieceRank p then 0 else entry l (i - pieceRank p) (j - pieceRank p)

theorem entry_symm (l : List ℕ) (i j : ℕ) : entry l i j = entry l j i := by
  induction l generalizing i j with
  | nil => rfl
  | cons p l ih =>
    simp only [entry]
    split_ifs <;> first | rfl | exact pe_symm _ _ _ | exact ih _ _

/-- The block sum of `l`, as a matrix of size `n`. -/
def fm (n : ℕ) (l : List ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => entry l i j

theorem fm_cons_unit {n p : ℕ} (hp : p < 8) (l : List ℕ) :
    fm (n + 1) (p :: l) = orthogonalSumFin1 (U8.getD p 0) (fm n l) := by
  have hr : pieceRank p = 1 := by simp [pieceRank, hp]
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [fm, entry, hr, pe, hp]

theorem fm_cons_block {n p : ℕ} (hp : 8 ≤ p) (l : List ℕ) :
    fm (n + 2) (p :: l) = orthogonalSumFin2 (rank2T (Block.getD (p - 8) (0, 0, 0))) (fm n l) := by
  have hr : pieceRank p = 2 := by simp [pieceRank]; omega
  have hp' : ¬ p < 8 := by omega
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i <;>
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j <;>
    simp [fm, entry, hr, pe, hp', rank2T, rank2]

/-! ### Covering -/

/-- The block sums of rank `n`. -/
def S (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℤ) :=
  {F | ∃ l : List ℕ, (∀ p ∈ l, p < 12) ∧ rank l = n ∧ F = fm n l}

/-- The half of a piece: `2 · pe p = k² · pe (hcode p)`, `k = hsc p`. -/
def hcode (p : ℕ) : ℕ := [1, 0, 4, 6, 2, 7, 3, 5, 10, 11, 8, 9].getD p 0

/-- See `hcode`. -/
def hsc (p : ℕ) : ℤ := [1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2].getD p 1

theorem hcode_ok : ∀ p < 12, hcode p < 12 ∧ pieceRank (hcode p) = pieceRank p ∧
    ∀ i < pieceRank p, ∀ j < pieceRank p, hsc p * hsc p * pe (hcode p) i j = 2 * pe p i j := by
      decide

/-- The scale of coordinate `i` in the halves. -/
def sc : List ℕ → ℕ → ℤ
  | [], _ => 1
  | p :: l, i => if i < pieceRank p then hsc p else sc l (i - pieceRank p)

theorem rank_map_hcode (l : List ℕ) (hl : ∀ p ∈ l, p < 12) : rank (l.map hcode) = rank l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, rank]
    rw [(hcode_ok p (hl p (by simp))).2.1, ih fun q hq => hl q (by simp [hq])]

theorem entry_double (l : List ℕ) (hl : ∀ p ∈ l, p < 12) (i j : ℕ) :
    sc l i * sc l j * entry (l.map hcode) i j = 2 * entry l i j := by
  induction l generalizing i j with
  | nil => simp [entry]
  | cons p l ih =>
    obtain ⟨-, hr, hpe⟩ := hcode_ok p (hl p (by simp))
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    simp only [List.map_cons, entry, sc, hr]
    split_ifs with h1 h2
    · exact hpe i h1 j h2
    all_goals first | simp | exact ih' _ _

/-- **Doubling.** `2 · fm l` is represented by the block sum of the halves. -/
theorem represents_double {n : ℕ} (l : List ℕ) (hl : ∀ p ∈ l, p < 12) (p : ℕ) :
    LocallyRepresents (fm n (l.map hcode)) ((2 : ℤ) • fm n l) p :=
  represents_of_sub _ _ id (fun i => sc l i) fun i j => by
    simp only [fm, of_apply, id, Matrix.smul_apply, smul_eq_mul]
    exact entry_double l hl i j

theorem mem_S_cons_unit {n : ℕ} {c : ℤ} (hc : c ∈ U8) {F : Matrix (Fin n) (Fin n) ℤ}
    (hF : F ∈ S n) :
    orthogonalSumFin1 c F ∈ S (n + 1) := by
  obtain ⟨l, hl, hr, rfl⟩ := hF
  obtain ⟨p, hp, rfl⟩ : ∃ p, p < 8 ∧ U8.getD p 0 = c := by
    obtain ⟨p, hp, hpc⟩ := List.mem_iff_getElem.mp hc
    exact ⟨p, by simpa [U8] using hp, by simp [List.getD_eq_getElem?_getD, hp, hpc]⟩
  refine ⟨p :: l, fun q hq => ?_, by simp [rank, pieceRank, hp, hr]; omega,
      (fm_cons_unit hp l).symm⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · omega
  · exact hl q hq

theorem mem_S_cons_block {n : ℕ} {x : ℤ × ℤ × ℤ}
    (hx : x ∈ ([(2, 1, 2), (2, 1, 4)] : List (ℤ × ℤ × ℤ)))
    {F : Matrix (Fin n) (Fin n) ℤ} (hF : F ∈ S n) : orthogonalSumFin2 (rank2T x) F ∈ S (n + 2) := by
  obtain ⟨l, hl, hr, rfl⟩ := hF
  obtain ⟨p, hp8, hp10, rfl⟩ : ∃ p, 8 ≤ p ∧ p < 10 ∧ Block.getD (p - 8) (0, 0, 0) = x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [⟨8, by norm_num, by norm_num, rfl⟩, ⟨9, by norm_num, by norm_num, rfl⟩]
  refine ⟨p :: l, fun q hq => ?_, by simp [rank, pieceRank, show ¬ p < 8 by omega, hr]; omega,
    (fm_cons_block hp8 l).symm⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · omega
  · exact hl q hq

theorem double_S {n : ℕ} {F : Matrix (Fin n) (Fin n) ℤ} (hF : F ∈ S n) :
    ∃ F' ∈ S n, LocallyRepresents F' ((2 : ℤ) • F) 2 := by
  obtain ⟨l, hl, hr, rfl⟩ := hF
  refine ⟨fm n (l.map hcode), ⟨l.map hcode, fun q hq => ?_, by rw [rank_map_hcode l hl, hr], rfl⟩,
    represents_double l hl 2⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact (hcode_ok p (hl p hp)).1

theorem covers_zero : Covers2 (S 0) := fun T _ _ =>
  ⟨fm 0 [], ⟨[], by simp, rfl, rfl⟩, locallyRepresents_of_eq 0 (Subsingleton.elim _ _) 2⟩

theorem covers_one : Covers2 (S 1) := by
  intro T _ hdet
  have h0 : T 0 0 ≠ 0 := by rwa [det_fin_one] at hdet
  obtain ⟨c, hc, hrep⟩ := unary (T 0 0).natAbs (T 0 0) rfl h0
  have hS : !![c] ∈ S 1 := by
    have := mem_S_cons_unit hc (show fm 0 [] ∈ S 0 from ⟨[], by simp, rfl, rfl⟩)
    convert this using 1
    ext i j; fin_cases i; fin_cases j; rfl
  refine ⟨_, hS, ?_⟩
  convert hrep using 1
  ext i j; fin_cases i; fin_cases j; rfl

/-- **The block sums cover every rank.** -/
theorem covers_fm : ∀ n, Covers2 (S n)
  | 0 => covers_zero
  | 1 => covers_one
  | n + 2 => covers_step (covers_fm n) (covers_fm (n + 1))
      (fun c hc F hF => ⟨_, mem_S_cons_unit hc hF, locallyRepresents_of_eq 1 (by simp) 2⟩)
      (fun x hx F hF => ⟨_, mem_S_cons_block hx hF, locallyRepresents_of_eq 1 (by simp) 2⟩)
      (fun F hF => double_S hF)

/-! ### Permutations of the pieces -/

theorem rank_perm {l l' : List ℕ} (h : l.Perm l') : rank l = rank l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [rank, ih]
  | swap x y l => simp only [rank]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `σ` maps the coordinates of the block sum of `l'` to those of `l`, preserving the entries. -/
def SubE (l l' : List ℕ) (σ : ℕ → ℕ) : Prop :=
  (∀ i, i < rank l' → σ i < rank l) ∧
    ∀ i j, i < rank l' → j < rank l' → entry l (σ i) (σ j) = entry l' i j

theorem subE_of_perm {l l' : List ℕ} (h : l.Perm l') : ∃ σ, SubE l l' σ := by
  induction h with
  | nil => exact ⟨id, fun i hi => by simp [rank] at hi, fun i j hi => by simp [rank] at hi⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ, he⟩ := ih
    refine ⟨fun i => if i < pieceRank x then i else pieceRank x + σ (i - pieceRank x),
        fun i hi => ?_, fun i j hi hj => ?_⟩
    · simp only [rank] at hi ⊢
      split_ifs with h
      · omega
      · have := hσ (i - pieceRank x) (by omega); omega
    · simp only [rank] at hi hj
      have e := he (i - pieceRank x) (j - pieceRank x)
      simp only [entry]
      split_ifs <;> first
        | rfl
        | omega
        | (simp only [Nat.add_sub_cancel_left]; exact e (by omega) (by omega))
  | swap x y l =>
    refine ⟨fun i => if i < pieceRank x then pieceRank y + i else if i <
      pieceRank x + pieceRank y then i - pieceRank x else i,
      fun i hi => ?_, fun i j hi hj => ?_⟩
    · simp only [rank] at hi ⊢; split_ifs <;> omega
    · simp only [rank] at hi hj
      simp only [entry]
      split_ifs <;> first | rfl | omega | (congr 1 <;> omega)
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁, e₁⟩ := ih₁
    obtain ⟨σ₂, h₂, e₂⟩ := ih₂
    exact ⟨σ₁ ∘ σ₂, fun i hi => h₁ _ (h₂ i hi), fun i j hi hj => by
      simp only [Function.comp]; rw [e₁ _ _ (h₂ i hi) (h₂ j hj), e₂ _ _ hi hj]⟩

/-! ### Witnesses -/

/-- `Witness k c l`: `I_k` represents `c² · fm l` exactly. -/
def Witness (k : ℕ) (c : ℤ) (l : List ℕ) : Prop :=
  ∃ X : ℕ → ℕ → ℤ, ∀ i j, i < rank l → j < rank l →
    ∑ a ∈ Finset.range k, X a i * X a j = c * c * entry l i j

theorem Witness.perm {k : ℕ} {c : ℤ} {l l' : List ℕ} (h : Witness k c l) (hp : l.Perm l') :
    Witness k c l' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨σ, hσ, he⟩ := subE_of_perm hp
  exact ⟨fun a i => X a (σ i), fun i j hi hj => by rw [hX _ _ (hσ i hi) (hσ j hj), he i j hi hj]⟩

/-- A witness with `c` odd gives a representation over `ℤ₂`. -/
theorem Witness.locallyRepresents {k : ℕ} {c : ℤ} {l : List ℕ} (h : Witness k c l)
    (hc : ¬ (2 : ℤ) ∣ c) :
    LocallyRepresents (1 : Matrix (Fin k) (Fin k) ℤ) (fm (rank l) l) 2 := by
  obtain ⟨X, hX⟩ := h
  set n := rank l
  have h1 : LocallyRepresents (1 : Matrix (Fin k) (Fin k) ℤ) ((c * c) • fm n l) 2 := by
    refine locallyRepresents_of_eq (Matrix.of fun (a : Fin k) (i : Fin n) => X a i) ?_ 2
    ext i j
    simp only [Matrix.mul_one, Matrix.mul_apply, transpose_apply, of_apply, Matrix.smul_apply, fm,
      smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun a => X a i * X a j) k]
    exact hX i j i.isLt j.isLt
  have h2 : LocallyRepresents ((c * c) • fm n l) (fm n l) 2 := by
    refine locallyRepresents_conj Nat.prime_two (c • (1 : Matrix (Fin n) (Fin n) ℤ)) ?_ ?_
    · rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
    · rw [det_smul, det_one, mul_one]; exact not_two_dvd_pow hc _
  exact h1.trans h2

/-- The dot product of two lists of natural numbers. -/
def dotN : List ℕ → List ℕ → ℕ
  | a :: u, b :: v => a * b + dotN u v
  | _, _ => 0

/-- The sum of a list of natural numbers. -/
def sumN : List ℕ → ℕ
  | a :: u => a + sumN u
  | [] => 0

theorem dotN_eq_sum : ∀ (u v : List ℕ) (k : ℕ), u.length = k → v.length = k →
    (dotN u v : ℤ) = ∑ a ∈ Finset.range k, (u.getD a 0 : ℤ) * v.getD a 0
  | [], [], 0, _, _ => by simp [dotN]
  | a :: u, b :: v, k + 1, hu, hv => by
    rw [Finset.sum_range_succ', dotN, Nat.cast_add, Nat.cast_mul,
      dotN_eq_sum u v k (by simpa using hu) (by simpa using hv)]
    simp [add_comm]
  | [], _ :: _, _, hu, hv => by simp at hu hv; omega
  | _ :: _, [], _, hu, hv => by simp at hu hv; omega
  | [], [], _ + 1, hu, _ => by simp at hu
  | _ :: _, _ :: _, 0, hu, _ => by simp at hu

theorem sumN_eq_sum : ∀ (u : List ℕ) (k : ℕ), u.length = k →
    (sumN u : ℤ) = ∑ a ∈ Finset.range k, (u.getD a 0 : ℤ)
  | [], 0, _ => by simp [sumN]
  | a :: u, k + 1, hu => by
    rw [Finset.sum_range_succ', sumN, Nat.cast_add, sumN_eq_sum u k (by simpa using hu)]
    simp [add_comm]
  | [], _ + 1, hu => by simp at hu
  | _ :: _, 0, hu => by simp at hu

theorem pe_nonneg (p i j : ℕ) : 0 ≤ pe p i j := by
  have hU : ∀ q, 0 ≤ U8.getD q 0 := fun q => by
    rcases Nat.lt_or_ge q 8 with h | h
    · interval_cases q <;> decide
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [U8]; omega)]; simp
  have hB : ∀ q, 0 ≤ (Block.getD q (0, 0, 0)).1 ∧ 0 ≤ (Block.getD q (0, 0, 0)).2.1 ∧
      0 ≤ (Block.getD q (0, 0, 0)).2.2 := fun q => by
    rcases Nat.lt_or_ge q 4 with h | h
    · interval_cases q <;> decide
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [Block]; omega)]; decide
  unfold pe
  split_ifs
  exacts [hU p, (hB _).1, (hB _).2.2, (hB _).2.1]

theorem entry_nonneg (l : List ℕ) (i j : ℕ) : 0 ≤ entry l i j := by
  induction l generalizing i j with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [entry]
    split_ifs
    all_goals first | exact le_rfl | exact pe_nonneg _ _ _ | exact ih _ _

/-- The entries `(i, j)`, `j ≥ j₀`, of the Gram check of the digits `x + off` of the columns, for
the scale `c2 = c²`: `∑ (u + off)(v + off) + m off² = c2 F i j + off (∑ (u + off) + ∑ (v + off))`.
-/
def rowN (c2 off m : ℕ) (l : List ℕ) (u : List ℕ) (su i : ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | v :: vs, j => (dotN u v + m * off * off == c2 * (entry l i j).toNat + off * (su + sumN v)) &&
      rowN c2 off m l u su i vs (j + 1)

/-- The Gram check of the columns `us`, from index `i`, against the later columns. -/
def gramN (c2 off m : ℕ) (l : List ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | u :: us, i => rowN c2 off m l u (sumN u) i (u :: us) i && gramN c2 off m l us (i + 1)

theorem rowN_spec {c2 off m su i : ℕ} {l u : List ℕ} :
    ∀ (vs : List (List ℕ)) (j₀ : ℕ), rowN c2 off m l u su i vs j₀ = true →
      ∀ j (hj : j < vs.length), dotN u vs[j] + m * off * off =
        c2 * (entry l i (j₀ + j)).toNat + off * (su + sumN vs[j])
  | [], _, _, j, hj => by simp at hj
  | v :: vs, j₀, h, j, hj => by
    simp only [rowN, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := rowN_spec vs (j₀ + 1) h.2 j (by simpa using hj)
      simpa [show j₀ + 1 + j = j₀ + (j + 1) by omega] using this

theorem gramN_spec {c2 off m : ℕ} {l : List ℕ} :
    ∀ (us : List (List ℕ)) (i₀ : ℕ), gramN c2 off m l us i₀ = true →
      ∀ i j (hij : i ≤ j) (hj : j < us.length), dotN us[i] us[j] + m * off * off =
        c2 * (entry l (i₀ + i) (i₀ + j)).toNat + off * (sumN us[i] + sumN us[j])
  | [], _, _, i, j, _, hj => by simp at hj
  | u :: us, i₀, h, i, j, hij, hj => by
    simp only [gramN, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using rowN_spec (u :: us) i₀ h.1 j hj
    | succ i =>
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := gramN_spec us (i₀ + 1) h.2 i j (by omega) (by simpa using hj)
      simpa [show i₀ + 1 + i = i₀ + (i + 1) by omega,
          show i₀ + 1 + j = i₀ + (j + 1) by omega] using this

/-- The `k` base-`B` digits of `x`, lowest first. -/
def digits (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % B :: digits B k (x / B)

theorem length_digits (B : ℕ) : ∀ k x, (digits B k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [digits, length_digits B k]

/-- The columns of length `m` of a list. -/
def splitN (m : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | k + 1, e => e.take m :: splitN m k (e.drop m)

theorem length_splitN (m : ℕ) : ∀ k e, (splitN m k e).length = k
  | 0, _ => rfl
  | k + 1, e => by simp [splitN, length_splitN m k]

theorem length_mem_splitN (m : ℕ) : ∀ k (e : List ℕ),
  e.length = k * m → ∀ u ∈ splitN m k e, u.length = m
  | 0, _, _, u, hu => by simp [splitN] at hu
  | k + 1, e, he, u, hu => by
    simp only [splitN, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp [he, Nat.succ_mul]
    · exact length_mem_splitN m k _ (by simp [he, Nat.succ_mul]) u hu

/-- The check of one packed witness for `l`: the base-`B` digits of `x` are an odd scale `c`, then
the `n` columns of `m` entries, each shifted by `off`. -/
def checkOne (B off n m : ℕ) (l : List ℕ) (x : ℕ) : Bool :=
  match digits B (n * m + 1) x with
  | c :: e => (rank l == n) && (c % 2 == 1) && gramN (c * c) off m l (splitN m n e) 0
  | [] => false

theorem good_of_checkOne {B off n m : ℕ} {l : List ℕ} {x : ℕ} (h : checkOne B off n m l x = true) :
    ∃ c : ℤ, ¬ (2 : ℤ) ∣ c ∧ Witness m c l := by
  unfold checkOne at h
  obtain ⟨c, e, hd⟩ : ∃ c e, digits B (n * m + 1) x = c :: e := by
    cases hx : digits B (n * m + 1) x with
    | nil => simpa using congrArg List.length hx |>.symm.trans (length_digits B _ x) |>.symm
    | cons c e => exact ⟨c, e, rfl⟩
  rw [hd] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hr, hc⟩, hg⟩ := h
  have he : e.length = n * m := by
    have := length_digits B (n * m + 1) x; rw [hd] at this; simpa using this
  set cols := splitN m n e
  have hlen : cols.length = n := length_splitN m n e
  have hcol : ∀ u ∈ cols, u.length = m := length_mem_splitN m n e he
  refine ⟨c, by omega, fun a i => ((cols.getD i []).getD a 0 : ℤ) - off, fun i j hi hj => ?_⟩
  have key : ∀ i j, i ≤ j → j < rank l →
      ∑ a ∈ Finset.range m, (((cols.getD i []).getD a 0 : ℤ) - off) *
        (((cols.getD j []).getD a 0 : ℤ) - off) =
        c * c * entry l i j := by
    intro i j hij hj
    have hj' : j < cols.length := by omega
    have hi' : i < cols.length := by omega
    have g := gramN_spec cols 0 hg i j hij hj'
    simp only [zero_add] at g
    have g' : (dotN cols[i] cols[j] : ℤ) + m * off * off =
        c * c * entry l i j + off * ((sumN cols[i] : ℤ) + sumN cols[j]) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) g
      push_cast at this
      rwa [Int.toNat_of_nonneg (entry_nonneg l i j)] at this
    rw [dotN_eq_sum _ _ m (hcol _ (List.getElem_mem hi')) (hcol _ (List.getElem_mem hj')),
      sumN_eq_sum _ m (hcol _ (List.getElem_mem hi')),
      sumN_eq_sum _ m (hcol _ (List.getElem_mem hj'))] at g'
    have e1 : cols.getD i [] = cols[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have e2 : cols.getD j [] = cols[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [e1, e2]
    have expand : ∑ a ∈ Finset.range m, (((cols[i]).getD a 0 : ℤ) - off) *
        (((cols[j]).getD a 0 : ℤ) - off) =
        ∑ a ∈ Finset.range m, ((cols[i]).getD a 0 : ℤ) * (cols[j]).getD a 0 -
          off * (∑ a ∈ Finset.range m, ((cols[i]).getD a 0 : ℤ) + ∑ a ∈ Finset.range m,
          ((cols[j]).getD a 0 : ℤ)) +
          m * off * off := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [expand]; linarith
  rcases le_total i j with hij | hij
  · exact key i j hij hj
  · rw [entry_symm]; simpa only [mul_comm] using key j i hij hi

/-! ### Enumeration -/

/-- The sorted lists of pieces `≥ lo` of rank `r` (fuel `f ≥ r`). -/
def generate : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | f + 1, lo, r + 1 => (List.range' lo (12 - lo)).flatMap fun p =>
      if pieceRank p ≤ r + 1 then (generate f p (r + 1 - pieceRank p)).map (p :: ·) else []

theorem mem_generate : ∀ (l : List ℕ) (f lo r : ℕ),
    l.Pairwise (· ≤ ·) → (∀ p ∈ l, lo ≤ p ∧ p < 12) →
    rank l = r → r ≤ f → l ∈ generate f lo r
  | [], f, lo, r, _, _, hr, _ => by subst hr; cases f <;> simp [generate, rank]
  | p :: l, f, lo, r, hs, hb, hr, hf => by
    simp only [rank] at hr
    have hk := pieceRank_pos p
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hp := hb p (by simp)
    rw [List.pairwise_cons] at hs
    simp only [generate, List.mem_flatMap, List.mem_range']
    refine ⟨p, ⟨p - lo, by omega, by omega⟩, ?_⟩
    simp only [show pieceRank p ≤ r + 1 from by omega, ↓reduceIte]
    exact List.mem_map_of_mem (mem_generate l f p (r + 1 - pieceRank p) hs.2
      (fun q hq => ⟨hs.1 q hq, (hb q (by simp [hq])).2⟩) (by omega) (by omega))

/-- A family of witnesses for the sorted lists of rank `n` gives the representations over `ℤ₂`. -/
theorem represents_two_of_witness {n m : ℕ}
    (h : ∀ l ∈ generate n 0 n, ∃ c : ℤ, ¬ (2 : ℤ) ∣ c ∧ Witness m c l)
    (T : Matrix (Fin n) (Fin n) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) :
    LocallyRepresents (1 : Matrix (Fin m) (Fin m) ℤ) T 2 := by
  obtain ⟨F, ⟨l, hl, hr, rfl⟩, hFT⟩ := covers_fm n T hT hdet
  set l' := l.insertionSort (· ≤ ·)
  have hp : l'.Perm l := List.perm_insertionSort _ l
  obtain ⟨c, hc, hw⟩ := h l' (mem_generate l' n 0 n (List.pairwise_insertionSort _ l)
    (fun q hq => ⟨Nat.zero_le _, hl q (hp.subset hq)⟩) ((rank_perm hp).trans hr) le_rfl)
  have := (hw.perm hp).locallyRepresents hc
  subst hr
  exact this.trans hFT

/-! ### Tables of witnesses -/

/-- `l` has a witness in `I_m` with an odd scale. -/
def Good (m : ℕ) (l : List ℕ) : Prop := ∃ c : ℤ, ¬ (2 : ℤ) ∣ c ∧ Witness m c l

/-- The check of a table of packed witnesses for the lists `ls`, in order. -/
def check (B off n m : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | l :: ls, x :: xs => checkOne B off n m l x && check B off n m ls xs
  | _ :: _, [] => false

theorem good_of_check {B off n m : ℕ} : ∀ {ls : List (List ℕ)} {xs : List ℕ},
    check B off n m ls xs = true →
    ∀ l ∈ ls, Good m l
  | [], _, _, l, hl => by simp at hl
  | _ :: _, [], h, _, _ => by simp [check] at h
  | l' :: ls, x :: xs, h, l, hl => by
    simp only [check, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hl with rfl | hl
    · exact good_of_checkOne h.1
    · exact good_of_check h.2 l hl

/-- A leaf of the tree of checks. -/
theorem good_leaf {B off n m f lo r : ℕ} {pre : List ℕ} {xs : List ℕ}
    (h : check B off n m ((generate f lo r).map (pre ++ ·)) xs = true) : ∀ t ∈ generate f lo r,
    Good m (pre ++ t) :=
  fun _ ht => good_of_check h _ (List.mem_map_of_mem ht)

/-- A node of the tree of checks: split by the next piece. -/
theorem good_node {m f lo r : ℕ} {pre : List ℕ}
    (h : ∀ p, lo ≤ p → p < 12 → pieceRank p ≤ r + 1 → ∀ t ∈ generate f p (r + 1 - pieceRank p),
    Good m (pre ++ p :: t)) :
    ∀ t ∈ generate (f + 1) lo (r + 1), Good m (pre ++ t) := by
  intro _ ht
  simp only [generate, List.mem_flatMap, List.mem_range'] at ht
  obtain ⟨p, ⟨i, hi, rfl⟩, hp⟩ := ht
  split_ifs at hp with hr
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hp
    exact h _ (by omega) (by omega) hr t' ht'
  · simp at hp

/-- **`I_m` represents every form of rank `n` over `ℤ₂`**, from a tree of checks. -/
theorem represents_two_of_good {n m : ℕ} (h : ∀ t ∈ generate n 0 n, Good m ([] ++ t))
    (T : Matrix (Fin n) (Fin n) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) :
    LocallyRepresents (1 : Matrix (Fin m) (Fin m) ℤ) T 2 :=
  represents_two_of_witness (fun l hl => h l hl) T hT hdet

end KimKimOh.Pieces
