import KimKimOh.Genus.TwoAdicData

/-!
# 2-adic normal forms of binaries and ternaries

Every binary (ternary) integer matrix of nonzero determinant is represented over `ℤ₂` by one of the
finitely many normal forms `NF2` (`NF3`): `rank2_normalForm`, `rank3_normalForm`. Hence a host that
represents each normal form exactly represents every binary (ternary) over `ℤ₂`
(`rank3_two_of_normalForm`).

The proof splits off a unit (an odd diagonal entry, `split_odd`) or an even unimodular block (an
odd off-diagonal entry with even diagonal, `split_even`) by a change of basis of odd determinant
(`locallyRepresents_conj`), and halves a form with even entries (`dbl2`, `dbl3`: `2 F` is
represented by a normal form). The units are classified modulo 8 and the even blocks by the
determinant modulo 8 (dyadic Hensel lemma, `hensel_two`).
-/

open Matrix

namespace KimKimOh.TwoAdic

open Local LocalRank2 LocalRank3

/-! ### Generalities -/

/-- The `2 × 2` matrix with the entries of a list. -/
def matrix22 (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => l.getD (2 * i.val + j.val) 0

/-- The `3 × 3` matrix with the entries of a list. -/
def matrix33 (l : List ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => l.getD (3 * i.val + j.val) 0

/-- The binary of a triple. -/
def rank2T (x : ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ := rank2 x.1 x.2.1 x.2.2

theorem rank2_transpose (a b c : ℤ) : (rank2 a b c)ᵀ = rank2 a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Doubling a local representation. -/
theorem LocallyRepresents.smul_two {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℤ}
    {B : Matrix κ κ ℤ} (h : LocallyRepresents A B 2) :
    LocallyRepresents ((2 : ℤ) • A) ((2 : ℤ) • B) 2 := by
  intro k
  obtain ⟨X, hX⟩ := h k
  refine ⟨X, fun i j => ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul,
    ← mul_sub]
  exact dvd_mul_of_dvd_right (hX i j) 2

/-- **Orthogonal sums** `⟨c₁⟩ ⊥ ⟨c₂⟩`. -/
theorem orthogonal11 {p : ℕ} {c₁ c₂ a b : ℤ} (h₁ : LocallyRepresents !![c₁] !![a] p)
    (h₂ : LocallyRepresents !![c₂] !![b] p) :
    LocallyRepresents (rank2 c₁ 0 c₂) (rank2 a 0 b) p := by
  intro k
  obtain ⟨U, hU⟩ := h₁ k
  obtain ⟨V, hV⟩ := h₂ k
  refine ⟨!![U 0 0, 0; 0, V 0 0], fun i j => ?_⟩
  have hu := hU 0 0
  have hv := hV 0 0
  simp [Matrix.mul_apply] at hu hv
  fin_cases i <;> fin_cases j <;> simp [rank2, Matrix.mul_apply, Fin.sum_univ_two]
  · convert hu using 1
  · convert hv using 1

/-- **Orthogonal sums** `⟨c⟩ ⊥ B`. -/
theorem orthogonal12 {p : ℕ} {c a x y z x' y' z' : ℤ} (h₁ : LocallyRepresents !![c] !![a] p)
    (h₂ : LocallyRepresents (rank2 x y z) (rank2 x' y' z') p) :
    LocallyRepresents (rank3Matrix c 0 x 0 y z) (rank3Matrix a 0 x' 0 y' z') p := by
  intro k
  obtain ⟨U, hU⟩ := h₁ k
  obtain ⟨V, hV⟩ := h₂ k
  refine ⟨!![U 0 0, 0, 0; 0, V 0 0, V 0 1; 0, V 1 0, V 1 1], fun i j => ?_⟩
  have hu := hU 0 0
  have h00 := hV 0 0
  have h01 := hV 0 1
  have h10 := hV 1 0
  have h11 := hV 1 1
  simp [Matrix.mul_apply] at hu
  simp [rank2, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  fin_cases i <;> fin_cases j <;> simp [rank3Matrix, Matrix.mul_apply, Fin.sum_univ_three]
  · convert hu using 1
  · convert h00 using 1
  · convert h01 using 1
  · convert h10 using 1
  · convert h11 using 1

/-! ### Units -/

/-- **The unary normal forms.** Every nonzero `t` is represented over `ℤ₂` by `⟨c⟩`, `c ∈ U8`. -/
theorem unary : ∀ (n : ℕ) (t : ℤ), t.natAbs = n → t ≠ 0 → ∃ c ∈ U8,
    LocallyRepresents !![c] !![t] 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn ht
  rcases Int.emod_two_eq_zero_or_one t with h2 | h2
  · obtain ⟨t₁, rfl⟩ : (2 : ℤ) ∣ t := Int.dvd_of_emod_eq_zero h2
    have ht₁ : t₁ ≠ 0 := by rintro rfl; simp at ht
    obtain ⟨c₁, hc₁, h₁⟩ :=
      ih t₁.natAbs (by rw [← hn, Int.natAbs_mul]; have := Int.natAbs_pos.mpr ht₁; simp; omega)
      t₁ rfl ht₁
    have h₂ : LocallyRepresents !![2 * c₁] !![2 * t₁] 2 := by
      have := LocallyRepresents.smul_two h₁
      rwa [show (2 : ℤ) • !![c₁] = !![2 * c₁] by ext i j; fin_cases i; fin_cases j; simp,
        show (2 : ℤ) • !![t₁] = !![2 * t₁] by ext i j; fin_cases i; fin_cases j; simp] at this
    have hq (u : ℤ) : LocallyRepresents !![u] !![2 * (2 * u)] 2 :=
      locallyRepresents_of_eq !![2]
          (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring) 2
    simp only [U8, List.mem_cons, List.not_mem_nil, or_false] at hc₁
    rcases hc₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp [U8], h₂⟩
    · exact ⟨1, by simp [U8], (hq 1).trans h₂⟩
    · exact ⟨6, by simp [U8], h₂⟩
    · exact ⟨10, by simp [U8], h₂⟩
    · exact ⟨3, by simp [U8], (hq 3).trans h₂⟩
    · exact ⟨14, by simp [U8], h₂⟩
    · exact ⟨5, by simp [U8], (hq 5).trans h₂⟩
    · exact ⟨7, by simp [U8], (hq 7).trans h₂⟩
  · refine ⟨t % 8, ?_, ?_⟩
    · have : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [U8, h]
    · refine hensel_two _ (by ext i j; fin_cases i; fin_cases j; rfl) _
        (by ext i j; fin_cases i; fin_cases j; rfl)
        !![1] !![1] (fun i j => ?_) (fun i => ?_) (fun i j => ?_) <;>
        fin_cases i <;> (try fin_cases j) <;> simp [Matrix.mul_apply] <;> omega

/-! ### Even blocks -/

/-- The test of an even block class: its type and a dyadic Hensel witness. -/
def checkE (a b c : ℤ) (e : ℕ × List ℤ × List ℤ) : Bool :=
  let K := if e.1 = 0 then rank2 2 1 2 else rank2 2 1 4
  decide (∀ i j, (((matrix22 e.2.1)ᵀ * K * matrix22 e.2.1) i j - rank2 a b c i j) % 4 = 0) &&
    decide (∀ i, (((matrix22 e.2.1)ᵀ * K * matrix22 e.2.1) i i - rank2 a b c i i) % 8 = 0) &&
    decide (∀ i j, (((matrix22 e.2.1)ᵀ * K * matrix22 e.2.2) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) % 2 = 0)

theorem etab_ok : ∀ a : ℕ, a < 4 → ∀ b : ℕ, b < 2 → ∀ c : ℕ, c < 4 →
    checkE (2 * a) (2 * b + 1) (2 * c) (etab.getD (8 * a + 4 * b + c) (0, [], [])) = true := by
  decide +kernel

/-- **Even unimodular blocks.** `[a, b, c]` with `a`, `c` even and `b` odd is represented over `ℤ₂`
by `[2, 1, 2]` or `[2, 1, 4]`. -/
theorem even_block (a b c : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 1) (hc : c % 2 = 0) :
    ∃ x ∈ ([(2, 1, 2), (2, 1, 4)] : List (ℤ × ℤ × ℤ)),
    LocallyRepresents (rank2T x) (rank2 a b c) 2 := by
  obtain ⟨a', ha4, ha'⟩ : ∃ a' : ℕ, a' < 4 ∧ a % 8 = 2 * a' := by
    have : a % 8 = 0 ∨ a % 8 = 2 ∨ a % 8 = 4 ∨ a % 8 = 6 := by omega
    rcases this with h | h | h | h
    exacts [⟨0, by norm_num, by omega⟩, ⟨1, by norm_num, by omega⟩, ⟨2, by norm_num, by omega⟩,
      ⟨3, by norm_num, by omega⟩]
  obtain ⟨b', hb2, hb'⟩ : ∃ b' : ℕ, b' < 2 ∧ b % 4 = 2 * b' + 1 := by
    have : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases this with h | h
    exacts [⟨0, by norm_num, by omega⟩, ⟨1, by norm_num, by omega⟩]
  obtain ⟨c', hc4, hc'⟩ : ∃ c' : ℕ, c' < 4 ∧ c % 8 = 2 * c' := by
    have : c % 8 = 0 ∨ c % 8 = 2 ∨ c % 8 = 4 ∨ c % 8 = 6 := by omega
    rcases this with h | h | h | h
    exacts [⟨0, by norm_num, by omega⟩, ⟨1, by norm_num, by omega⟩, ⟨2, by norm_num, by omega⟩,
      ⟨3, by norm_num, by omega⟩]
  have hk := etab_ok a' ha4 b' hb2 c' hc4
  set e := etab.getD (8 * a' + 4 * b' + c') (0, [], [])
  have key (K : Matrix (Fin 2) (Fin 2) ℤ) (hK : Kᵀ = K)
      (h4 : ∀ i j, (((matrix22 e.2.1)ᵀ * K * matrix22 e.2.1) i j -
      rank2 (2 * a') (2 * b' + 1) (2 * c') i j) % 4 = 0)
      (h8 : ∀ i, (((matrix22 e.2.1)ᵀ * K * matrix22 e.2.1) i i -
          rank2 (2 * a') (2 * b' + 1) (2 * c') i i) % 8 = 0)
      (hY : ∀ i j, (((matrix22 e.2.1)ᵀ * K * matrix22 e.2.2) i j -
          (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) % 2 = 0) :
      LocallyRepresents K (rank2 a b c) 2 := by
    refine hensel_two K hK _ (rank2_transpose a b c) _ _ (fun i j => ?_) (fun i => ?_)
      (fun i j => Int.dvd_of_emod_eq_zero (hY i j))
    · have h := h4 i j
      fin_cases i <;> fin_cases j <;> simp [rank2] at h ⊢ <;> omega
    · have h := h8 i
      fin_cases i <;> simp [rank2] at h ⊢ <;> omega
  unfold checkE at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨h4, h8⟩, hY⟩ := hk
  by_cases he : e.1 = 0
  · simp only [he, ite_true] at h4 h8 hY
    exact ⟨(2, 1, 2), by simp, key _ (rank2_transpose 2 1 2) (by exact_mod_cast h4)
      (by exact_mod_cast h8)
      (by exact_mod_cast hY)⟩
  · simp only [he, ite_false] at h4 h8 hY
    exact ⟨(2, 1, 4), by simp, key _ (rank2_transpose 2 1 4) (by exact_mod_cast h4)
      (by exact_mod_cast h8)
      (by exact_mod_cast hY)⟩

/-! ### Lists -/

theorem getD_eq {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_mem {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [getD_eq d h]; exact List.getElem_mem h

theorem exists_getD {α : Type*} {l : List α} {x : α} (d : α) (hx : x ∈ l) :
    ∃ i, i < l.length ∧ l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, getD_eq d hi⟩

/-! ### Binaries -/

theorem NormalForm2_length : NF2.length = 40 := rfl

theorem mem_NormalForm2_diagonal : ∀ c₁ ∈ U8, ∀ c₂ ∈ U8,
    c₁ ≤ c₂ → ((c₁, 0, c₂) : ℤ × ℤ × ℤ) ∈ NF2 := by decide

theorem blocks_sub_NormalForm2 : ∀ x ∈ ([(2, 1, 2), (2, 1, 4)] : List (ℤ × ℤ × ℤ)), x ∈ NF2 := by
  decide

theorem NormalForm2_cases : ∀ x ∈ NF2, (x.2.1 = 0 ∧ x.1 ∈ U8 ∧ x.2.2 ∈ U8) ∨
    x ∈ ([(2, 1, 2), (2, 1, 4), (4, 2, 4), (4, 2, 8)] : List (ℤ × ℤ × ℤ)) := by decide

theorem double2_ok : ∀ i : ℕ, i < 40 → (dbl2.getD i (0, [])).1 < 40 ∧
    (matrix22 (dbl2.getD i (0, [])).2)ᵀ * rank2T (NF2.getD (dbl2.getD i (0, [])).1 (0, 0, 0)) *
      matrix22 (dbl2.getD i (0, [])).2 = (2 : ℤ) • rank2T (NF2.getD i (0, 0, 0)) := by
  decide +kernel

/-- `2 F` is represented by a normal form, for every binary normal form `F`. -/
theorem double2_represents {x : ℤ × ℤ × ℤ} (hx : x ∈ NF2) :
    ∃ y ∈ NF2, LocallyRepresents (rank2T y) ((2 : ℤ) • rank2T x) 2 := by
  obtain ⟨i, hi, rfl⟩ := exists_getD (0, 0, 0) hx
  obtain ⟨hj, h⟩ := double2_ok i (NormalForm2_length ▸ hi)
  exact ⟨_, getD_mem _ (NormalForm2_length ▸ hj), locallyRepresents_of_eq _ h 2⟩

theorem swap_rank2 (a b c : ℤ) :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * rank2 c b a * !![0, 1; 1, 0] = rank2 a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rank2, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Splitting off an odd unit** from a binary. -/
theorem rank2_split (a b c : ℤ) (ha : a % 2 = 1) (hdet : a * c - b * b ≠ 0) :
    ∃ x ∈ NF2, LocallyRepresents (rank2T x) (rank2 a b c) 2 := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨c₁, hc₁, h₁⟩ := unary _ a rfl ha0
  obtain ⟨c₂, hc₂, h₂⟩ := unary _ (a * (a * c - b * b)) rfl (mul_ne_zero ha0 hdet)
  have h12 := orthogonal11 h₁ h₂
  have hS : (!![1, -b; 0, a] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * rank2 a b c * !![1, -b; 0, a] =
      rank2 a 0 (a * (a * c - b * b)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
        [rank2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hconj := locallyRepresents_conj Nat.prime_two _ hS (by simp [Matrix.det_fin_two]; omega)
  by_cases hle : c₁ ≤ c₂
  · exact ⟨(c₁, 0, c₂), mem_NormalForm2_diagonal c₁ hc₁ c₂ hc₂ hle, h12.trans hconj⟩
  · exact ⟨(c₂, 0, c₁), mem_NormalForm2_diagonal c₂ hc₂ c₁ hc₁ (by omega),
      ((locallyRepresents_of_eq _ (swap_rank2 c₁ 0 c₂) 2).trans h12).trans hconj⟩

/-- **The binary normal forms**: every binary with `2ᴺ ∤ det` is represented over `ℤ₂` by a form in
`NF2`. -/
theorem rank2_normalForm : ∀ (N : ℕ) (a b c : ℤ), ¬ (2 : ℤ) ^ N ∣ a * c - b * b →
    ∃ x ∈ NF2, LocallyRepresents (rank2T x) (rank2 a b c) 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b c hN
  have hdet : a * c - b * b ≠ 0 := fun h => hN (h ▸ dvd_zero _)
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  swap
  · exact rank2_split a b c ha hdet
  rcases Int.emod_two_eq_zero_or_one c with hc | hc
  swap
  · obtain ⟨x, hx, h⟩ := rank2_split c b a hc (by rwa [mul_comm])
    exact ⟨x, hx, h.trans (locallyRepresents_of_eq _ (swap_rank2 a b c) 2)⟩
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  swap
  · obtain ⟨x, hx, h⟩ := even_block a b c ha hb hc
    exact ⟨x, blocks_sub_NormalForm2 x hx, h⟩
  obtain ⟨a₁, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  obtain ⟨b₁, rfl⟩ := Int.dvd_of_emod_eq_zero hb
  obtain ⟨c₁, rfl⟩ := Int.dvd_of_emod_eq_zero hc
  have hdet' : 2 * a₁ * (2 * c₁) - 2 * b₁ * (2 * b₁) = 2 ^ 2 * (a₁ * c₁ - b₁ * b₁) := by ring
  rw [hdet'] at hN
  have hN2 : 2 ≤ N := by
    by_contra hlt
    exact hN (((pow_dvd_pow 2 (by omega : N ≤ 2))).mul_right _)
  have h' : ¬ (2 : ℤ) ^ (N - 2) ∣ a₁ * c₁ - b₁ * b₁ := fun ⟨t, ht⟩ =>
    hN ⟨t, by rw [ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN2]⟩
  obtain ⟨x₁, hx₁, h₁⟩ := ih (N - 2) (by omega) a₁ b₁ c₁ h'
  obtain ⟨y, hy, hy'⟩ := double2_represents hx₁
  refine ⟨y, hy, hy'.trans ?_⟩
  have := LocallyRepresents.smul_two h₁
  rwa [show (2 : ℤ) • rank2 a₁ b₁ c₁ = rank2 (2 * a₁) (2 * b₁) (2 * c₁) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rank2]] at this

theorem rank2_normalForm' (a b c : ℤ) (hdet : a * c - b * b ≠ 0) :
    ∃ x ∈ NF2, LocallyRepresents (rank2T x) (rank2 a b c) 2 := by
  refine rank2_normalForm (a * c - b * b).natAbs a b c fun h => ?_
  have h1 := Int.natAbs_le_of_dvd_ne_zero h hdet
  have h2 : (a * c - b * b).natAbs < 2 ^ (a * c - b * b).natAbs := Nat.lt_two_pow_self
  rw [Int.natAbs_pow] at h1
  simp at h1
  omega

/-! ### Ternaries -/

set_option maxRecDepth 10000 in
theorem NormalForm3_length : NF3.length = 152 := rfl

set_option maxRecDepth 100000 in
theorem double3_ok : ∀ i : ℕ, i < 152 → (dbl3.getD i (0, [])).1 < 152 ∧
    (matrix33 (dbl3.getD i (0, [])).2)ᵀ * (NF3.getD (dbl3.getD i (0, [])).1
      ⟨0, 0, 0, 0, 0, 0⟩).toMatrix *
      matrix33 (dbl3.getD i (0, [])).2 = (2 : ℤ) • (NF3.getD i ⟨0, 0, 0, 0, 0, 0⟩).toMatrix := by
  decide +kernel

/-- `2 F` is represented by a normal form, for every ternary normal form `F`. -/
theorem double3_represents {g : Form3} (hg : g ∈ NF3) :
    ∃ g' ∈ NF3, LocallyRepresents g'.toMatrix ((2 : ℤ) • g.toMatrix) 2 := by
  obtain ⟨i, hi, rfl⟩ := exists_getD ⟨0, 0, 0, 0, 0, 0⟩ hg
  obtain ⟨hj, h⟩ := double3_ok i (NormalForm3_length ▸ hi)
  exact ⟨_, getD_mem _ (NormalForm3_length ▸ hj), locallyRepresents_of_eq _ h 2⟩

/-- The blocks of `NF2`. -/
def blocks4 : List (ℤ × ℤ × ℤ) := [(2, 1, 2), (2, 1, 4), (4, 2, 4), (4, 2, 8)]

set_option maxRecDepth 100000 in
theorem mem_NormalForm3_block : ∀ c ∈ U8, ∀ x ∈ blocks4,
    (⟨c, 0, x.1, 0, x.2.1, x.2.2⟩ : Form3) ∈ NF3 := by
  decide +kernel

/-- The sorted diagonal normal form of `⟨c₀, c₁, c₂⟩`, with the permutation. -/
def sortTP (c₀ c₁ c₂ : ℤ) : Form3 × Matrix (Fin 3) (Fin 3) ℤ :=
  if c₀ ≤ c₁ then
    if c₁ ≤ c₂ then (⟨c₀, 0, c₁, 0, 0, c₂⟩, !![1, 0, 0; 0, 1, 0; 0, 0, 1])
    else if c₀ ≤ c₂ then (⟨c₀, 0, c₂, 0, 0, c₁⟩, !![1, 0, 0; 0, 0, 1; 0, 1, 0])
    else (⟨c₂, 0, c₀, 0, 0, c₁⟩, !![0, 0, 1; 1, 0, 0; 0, 1, 0])
  else
    if c₀ ≤ c₂ then (⟨c₁, 0, c₀, 0, 0, c₂⟩, !![0, 1, 0; 1, 0, 0; 0, 0, 1])
    else if c₁ ≤ c₂ then (⟨c₁, 0, c₂, 0, 0, c₀⟩, !![0, 1, 0; 0, 0, 1; 1, 0, 0])
    else (⟨c₂, 0, c₁, 0, 0, c₀⟩, !![0, 0, 1; 0, 1, 0; 1, 0, 0])

set_option maxRecDepth 100000 in
theorem sort3 : ∀ c₀ ∈ U8, ∀ c₁ ∈ U8, ∀ c₂ ∈ U8, (sortTP c₀ c₁ c₂).1 ∈ NF3 ∧
    (sortTP c₀ c₁ c₂).2ᵀ * (sortTP c₀ c₁ c₂).1.toMatrix * (sortTP c₀ c₁ c₂).2 =
    rank3Matrix c₀ 0 c₁ 0 0 c₂ := by
  decide +kernel

/-- Reindexings of a ternary. -/
def swap01 (g : Form3) : Form3 := ⟨g.c, g.b, g.a, g.e, g.d, g.f⟩
def swap02 (g : Form3) : Form3 := ⟨g.f, g.e, g.c, g.d, g.b, g.a⟩
def swap12 (g : Form3) : Form3 := ⟨g.a, g.d, g.f, g.b, g.e, g.c⟩

theorem swap01_represents (g : Form3) (p : ℕ) :
    LocallyRepresents (swap01 g).toMatrix g.toMatrix p :=
  locallyRepresents_of_eq !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp
        [swap01, Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]) p

theorem swap02_represents (g : Form3) (p : ℕ) :
    LocallyRepresents (swap02 g).toMatrix g.toMatrix p :=
  locallyRepresents_of_eq !![0, 0, 1; 0, 1, 0; 1, 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp
        [swap02, Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]) p

theorem swap12_represents (g : Form3) (p : ℕ) :
    LocallyRepresents (swap12 g).toMatrix g.toMatrix p :=
  locallyRepresents_of_eq !![1, 0, 0; 0, 0, 1; 0, 1, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp
        [swap12, Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]) p

theorem swap01_det (g : Form3) : (swap01 g).det = g.det := by
  simp [swap01, Form3.det, Form3.delta]; ring
theorem swap02_det (g : Form3) : (swap02 g).det = g.det := by
  simp [swap02, Form3.det, Form3.delta]; ring
theorem swap12_det (g : Form3) : (swap12 g).det = g.det := by
  simp [swap12, Form3.det, Form3.delta]; ring

/-- **Splitting off an odd unit** from a ternary. -/
theorem split_odd (g : Form3) (ha : g.a % 2 = 1) (hdet : g.det ≠ 0) :
    ∃ g₀ ∈ NF3, LocallyRepresents g₀.toMatrix g.toMatrix 2 := by
  have ha0 : g.a ≠ 0 := by omega
  set x' := g.a * (g.a * g.c - g.b * g.b)
  set y' := g.a * (g.a * g.e - g.b * g.d)
  set z' := g.a * (g.a * g.f - g.d * g.d)
  have hd' : x' * z' - y' * y' ≠ 0 := by
    have : x' * z' - y' * y' = g.a ^ 3 * g.det := by
      simp only [x', y', z', Form3.det, Form3.delta]; ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 3 ha0) hdet
  obtain ⟨x, hx, hxB⟩ := rank2_normalForm' x' y' z' hd'
  obtain ⟨c₀, hc₀, h₀⟩ := unary _ g.a rfl ha0
  have hS : (!![1, -g.b, -g.d; 0, g.a, 0; 0, 0, g.a] : Matrix (Fin 3) (Fin 3) ℤ)ᵀ * g.toMatrix *
      !![1, -g.b, -g.d; 0, g.a, 0; 0, 0, g.a] = rank3Matrix g.a 0 x' 0 y' z' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Form3.toMatrix, rank3Matrix, x', y', z', Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hconj := locallyRepresents_conj Nat.prime_two _ hS (by
    have : (!![1, -g.b, -g.d; 0, g.a, 0; 0, 0, g.a] : Matrix (Fin 3) (Fin 3) ℤ).det =
        g.a * g.a := by
      simp [Matrix.det_fin_three]
    rw [this]
    intro h
    have h2 : (2 : ℤ) ∣ g.a * g.a := by exact_mod_cast h
    rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod, ha] at h2
    norm_num at h2)
  have h12 : LocallyRepresents (rank3Matrix c₀ 0 x.1 0 x.2.1 x.2.2) (rank3Matrix g.a 0 x' 0 y' z')
      2 := orthogonal12 h₀ hxB
  rcases NormalForm2_cases x hx with ⟨h0, hx1, hx2⟩ | hb
  · obtain ⟨hmem, hP⟩ := sort3 c₀ hc₀ x.1 hx1 x.2.2 hx2
    rw [h0] at h12
    exact ⟨_, hmem, ((locallyRepresents_of_eq _ hP 2).trans h12).trans hconj⟩
  · exact ⟨_, mem_NormalForm3_block c₀ hc₀ x hb, h12.trans hconj⟩

/-- The change of basis splitting off the block `[a, b; b, c]` (`δ = ac - b²`), with the unit first.
-/
def evenS (a b c d e : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-(c * d - b * e), a * c - b * b, 0; -(a * e - b * d), 0, a * c - b * b; a * c - b * b, 0, 0]

theorem evenS_conj (g : Form3) : (evenS g.a g.b g.c g.d g.e)ᵀ * g.toMatrix *
    evenS g.a g.b g.c g.d g.e =
    rank3Matrix ((g.a * g.c - g.b * g.b) * g.det) 0 ((g.a * g.c - g.b * g.b) ^ 2 * g.a) 0
      ((g.a * g.c - g.b * g.b) ^ 2 * g.b) ((g.a * g.c - g.b * g.b) ^ 2 * g.c) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [evenS, Form3.toMatrix, rank3Matrix, Form3.det, Form3.delta, Matrix.mul_apply,
      Fin.sum_univ_three,
      -mul_eq_zero, -zero_eq_mul] <;> ring

theorem evenS_det (a b c d e : ℤ) : (evenS a b c d e).det = (a * c - b * b) ^ 3 := by
  simp [evenS, Matrix.det_fin_three]; ring

/-- **Splitting off an even unimodular block** from a ternary with even diagonal and odd `b`. -/
theorem split_even (g : Form3) (ha : g.a % 2 = 0) (hc : g.c % 2 = 0) (hb : g.b % 2 = 1)
    (hdet : g.det ≠ 0) :
    ∃ g₀ ∈ NF3, LocallyRepresents g₀.toMatrix g.toMatrix 2 := by
  have hδ2 : (g.a * g.c - g.b * g.b) % 2 = 1 := by
    have h1 : (g.a * g.c) % 2 = 0 := by rw [Int.mul_emod, ha]; simp
    have h2 : (g.b * g.b) % 2 = 1 := by rw [Int.mul_emod, hb]; norm_num
    omega
  have hsq : (g.a * g.c - g.b * g.b) ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hδ2]; norm_num
  have hδ0 : g.a * g.c - g.b * g.b ≠ 0 := by omega
  obtain ⟨x, hx, hxB⟩ :=
    even_block ((g.a * g.c - g.b * g.b) ^ 2 * g.a) ((g.a * g.c - g.b * g.b) ^ 2 * g.b)
    ((g.a * g.c - g.b * g.b) ^ 2 * g.c) (by rw [Int.mul_emod, ha]; simp)
    (by rw [Int.mul_emod, hsq, hb]; norm_num) (by rw [Int.mul_emod, hc]; simp)
  obtain ⟨c₀, hc₀, h₀⟩ := unary _ ((g.a * g.c - g.b * g.b) * g.det) rfl (mul_ne_zero hδ0 hdet)
  have hconj := locallyRepresents_conj Nat.prime_two _ (evenS_conj g) (by
    rw [evenS_det]
    intro h
    have h2 : (2 : ℤ) ∣ (g.a * g.c - g.b * g.b) ^ 3 := by exact_mod_cast h
    rw [Int.dvd_iff_emod_eq_zero, pow_succ, Int.mul_emod, hsq, hδ2] at h2
    norm_num at h2)
  have hb4 : x ∈ blocks4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [blocks4]
  exact ⟨_, mem_NormalForm3_block c₀ hc₀ x hb4, (orthogonal12 h₀ hxB).trans hconj⟩

/-- **The ternary normal forms**: every ternary with `2ᴺ ∤ det` is represented over `ℤ₂` by a form
in `NF3`. -/
theorem rank3_normalForm : ∀ (N : ℕ) (g : Form3), ¬ (2 : ℤ) ^ N ∣ g.det →
    ∃ g₀ ∈ NF3, LocallyRepresents g₀.toMatrix g.toMatrix 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN
  have hdet : g.det ≠ 0 := fun h => hN (h ▸ dvd_zero _)
  rcases Int.emod_two_eq_zero_or_one g.a with ha | ha
  swap
  · exact split_odd g ha hdet
  rcases Int.emod_two_eq_zero_or_one g.c with hc | hc
  swap
  · obtain ⟨g₀, hg₀, h⟩ := split_odd (swap01 g) hc (by rwa [swap01_det])
    exact ⟨g₀, hg₀, h.trans (swap01_represents g 2)⟩
  rcases Int.emod_two_eq_zero_or_one g.f with hf | hf
  swap
  · obtain ⟨g₀, hg₀, h⟩ := split_odd (swap02 g) hf (by rwa [swap02_det])
    exact ⟨g₀, hg₀, h.trans (swap02_represents g 2)⟩
  rcases Int.emod_two_eq_zero_or_one g.b with hb | hb
  swap
  · exact split_even g ha hc hb hdet
  rcases Int.emod_two_eq_zero_or_one g.d with hd | hd
  swap
  · obtain ⟨g₀, hg₀, h⟩ := split_even (swap12 g) ha hf hd (by rwa [swap12_det])
    exact ⟨g₀, hg₀, h.trans (swap12_represents g 2)⟩
  rcases Int.emod_two_eq_zero_or_one g.e with he | he
  swap
  · obtain ⟨g₀, hg₀, h⟩ := split_even (swap02 g) hf hc he (by rwa [swap02_det])
    exact ⟨g₀, hg₀, h.trans (swap02_represents g 2)⟩
  obtain ⟨a₁, ha₁⟩ := Int.dvd_of_emod_eq_zero ha
  obtain ⟨b₁, hb₁⟩ := Int.dvd_of_emod_eq_zero hb
  obtain ⟨c₁, hc₁⟩ := Int.dvd_of_emod_eq_zero hc
  obtain ⟨d₁, hd₁⟩ := Int.dvd_of_emod_eq_zero hd
  obtain ⟨e₁, he₁⟩ := Int.dvd_of_emod_eq_zero he
  obtain ⟨f₁, hf₁⟩ := Int.dvd_of_emod_eq_zero hf
  set g₁ : Form3 := ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩
  have hg : g.toMatrix = (2 : ℤ) • g₁.toMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Form3.toMatrix, g₁, ha₁, hb₁, hc₁, hd₁, he₁, hf₁]
  have hdet' : g.det = 2 ^ 3 * g₁.det := by
    simp only [Form3.det, Form3.delta, g₁, ha₁, hb₁, hc₁, hd₁, he₁, hf₁]; ring
  rw [hdet'] at hN
  have hN3 : 3 ≤ N := by
    by_contra hlt
    exact hN ((pow_dvd_pow 2 (by omega : N ≤ 3)).mul_right _)
  have h' : ¬ (2 : ℤ) ^ (N - 3) ∣ g₁.det := fun ⟨t, ht⟩ =>
    hN ⟨t, by rw [ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN3]⟩
  obtain ⟨g₂, hg₂, h₂⟩ := ih (N - 3) (by omega) g₁ h'
  obtain ⟨g₃, hg₃, h₃⟩ := double3_represents hg₂
  refine ⟨g₃, hg₃, h₃.trans ?_⟩
  rw [hg]
  exact LocallyRepresents.smul_two h₂

/-- The `6 × 3` matrix with the entries of a list. -/
def matrix63 (l : List ℤ) : Matrix (Fin 6) (Fin 3) ℤ :=
  Matrix.of fun i j => l.getD (3 * i.val + j.val) 0

/-- **Ternaries at 2 from the normal forms.** A senary host `G` representing each normal form
exactly represents every ternary of nonzero determinant over `ℤ₂`. -/
theorem rank3_two_of_normalForm (G : Matrix (Fin 6) (Fin 6) ℤ) (w : List (List ℤ))
    (hw : ∀ i : ℕ, i < 152 → (matrix63 (w.getD i []))ᵀ * G * matrix63 (w.getD i []) =
      (NF3.getD i ⟨0, 0, 0, 0, 0, 0⟩).toMatrix) (g : Form3) (hg : g.det ≠ 0) :
    LocallyRepresents G g.toMatrix 2 := by
  obtain ⟨g₀, hg₀, h⟩ := rank3_normalForm g.det.natAbs g fun h => by
    have h1 := Int.natAbs_le_of_dvd_ne_zero h hg
    have h2 : g.det.natAbs < 2 ^ g.det.natAbs := Nat.lt_two_pow_self
    rw [Int.natAbs_pow] at h1
    simp at h1
    omega
  obtain ⟨i, hi, rfl⟩ := exists_getD ⟨0, 0, 0, 0, 0, 0⟩ hg₀
  exact (locallyRepresents_of_eq _ (hw i (NormalForm3_length ▸ hi)) 2).trans h

end KimKimOh.TwoAdic
