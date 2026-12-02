import KimKimOh.Genus.TwoAdic
import KimKimOh.Genus.NAry

/-!
# 2-adic normal forms in every rank

`Covers2 S`: every symmetric integer matrix of rank `n` and nonzero determinant is represented over
`ℤ₂` by a member of `S`. The normal forms of rank `n + 2` cover once they absorb `⟨c⟩ ⊥ F₁`
(`c ∈ U8`, `F₁` a normal form of rank `n + 1`), `E ⊥ F₀` (`E` an even unimodular block, `F₀` a
normal form of rank `n`) and the doubles of themselves (`covers_step`): a form with an odd
diagonal entry splits off a unit (`split_unit`), one with even diagonal and an odd entry splits
off an even unimodular block (`split_block`), and one with all entries even is twice a form of
smaller determinant.

The tables are checked as scaled permutations (`subRepresents`): `F (σ i) (σ j) dᵢ dⱼ = T i j`.
-/

open Matrix

namespace KimKimOh.TwoAdicN

open Local LocalRank2 LocalRank3 TwoAdic NAry

/-- Every symmetric matrix of nonzero determinant is represented over `ℤ₂` by a member of `S`. -/
def Covers2 {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℤ)) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) ℤ, Tᵀ = T → T.det ≠ 0 → ∃ F ∈ S, LocallyRepresents F T 2

/-! ### Scaled permutations -/

theorem represents_of_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {p : ℕ}
    (F : Matrix ι ι ℤ) (T : Matrix κ κ ℤ) (σ : κ → ι) (d : κ → ℤ)
    (h : ∀ i j, d i * d j * F (σ i) (σ j) = T i j) : LocallyRepresents F T p := by
  refine locallyRepresents_of_eq (Matrix.of fun a j => if a = σ j then d j else 0) ?_ p
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← h i j]; ring

/-- The `n × n` matrix with the entries of a list. -/
def matrixN (n : ℕ) (l : List ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => l.getD (n * i.val + j.val) 0

/-- The `r × c` matrix with the entries of a list. -/
def matrixR (r c : ℕ) (l : List ℤ) : Matrix (Fin r) (Fin c) ℤ :=
  Matrix.of fun i j => l.getD (c * i.val + j.val) 0

/-- The map of `Fin (k + 1)` given by a list. -/
def finL (k : ℕ) (l : List ℕ) (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨l.getD i.val 0 % (k + 1), Nat.mod_lt _ k.succ_pos⟩

/-- The scalars of a list (default `1`). -/
def intL {m : ℕ} (l : List ℤ) (i : Fin m) : ℤ := l.getD i.val 1

/-- `F` represents `T` through the scaled permutation given by `σ` and `d` (a Boolean check). -/
def subRepresents {k : ℕ} (F T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (σ : List ℕ)
    (d : List ℤ) : Bool :=
  (List.finRange (k + 1)).all fun i => (List.finRange (k + 1)).all fun j =>
    intL d i * intL d j * F (finL k σ i) (finL k σ j) == T i j

theorem subRepresents_represents {k : ℕ} {F T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    {σ : List ℕ} {d : List ℤ}
    (h : subRepresents F T σ d = true) {p : ℕ} : LocallyRepresents F T p := by
  refine represents_of_sub F T (finL k σ) (intL d) fun i j => ?_
  simp only [subRepresents, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

/-- The `m` base-7 digits of `x`, shifted to `[-3, 3]`. -/
def dec7 (m x : ℕ) : List ℤ := (List.range m).map fun k => ((x / 7 ^ k % 7 : ℕ) : ℤ) - 3

/-- A bounded statement from its chunks. -/
theorem ball_of_chunks {P : ℕ → Prop} (C n : ℕ) (h : ∀ j < n, ∀ i < C, P (C * j + i)) :
    ∀ k < C * n, P k := by
  intro k hk
  have hC : 0 < C := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
  have h1 := h (k / C) (Nat.div_lt_of_lt_mul hk) (k % C) (Nat.mod_lt _ hC)
  rwa [Nat.div_add_mod] at h1

/-- `B` is the tail of `⟨a⟩ ⊥ B`. -/
theorem locallyRepresents_orthogonalSumFin1_tail {n : ℕ} (a : ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) :
    LocallyRepresents (orthogonalSumFin1 a B) B p := by
  refine locallyRepresents_of_eq (Matrix.of fun i j => if i = j.succ then 1 else 0) ?_ p
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    orthogonalSumFin1_succ_succ]

/-! ### Block sums -/

theorem orthogonalSumFin2_det (E : Matrix (Fin 2) (Fin 2) ℤ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) :
    (orthogonalSumFin2 E B).det = E.det * B.det := by
  let e : Fin (n + 2) ≃ Fin 2 ⊕ Fin n := (finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm
  have e0 : e 0 = Sum.inl 0 := by
    rw [← Equiv.eq_symm_apply]; ext; simp [e]
  have e1 : e 1 = Sum.inl 1 := by
    rw [← Equiv.eq_symm_apply]; ext; simp [e]
  have es (i : Fin n) : e i.succ.succ = Sum.inr i := by
    rw [← Equiv.eq_symm_apply]; ext; simp [e]
  have h : orthogonalSumFin2 E B = (Matrix.fromBlocks E 0 0 B).submatrix e e := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simp [e0]
      | succ j' => cases j' using Fin.cases with
        | zero => simp [e0, e1]
        | succ j'' => simp [e0, es]
    | succ i' => cases i' using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => simp [e0, e1]
        | succ j' => cases j' using Fin.cases with
          | zero => simp [e1]
          | succ j'' => simp [e1, es]
      | succ i'' => cases j using Fin.cases with
        | zero => simp [e0, es]
        | succ j' => cases j' using Fin.cases with
          | zero => simp [e1, es]
          | succ j'' => simp [es]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem exists_perm01 {n : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = j := by
  have h1 : Equiv.swap 0 i j ≠ 0 := by
    intro h
    apply hij
    have := congrArg (Equiv.swap 0 i) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact this.symm
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h => by simpa using congrArg Fin.val h
  refine ⟨Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm h1), Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-! ### The splittings -/

theorem not_two_dvd_pow {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) (k : ℕ) : ¬ (2 : ℤ) ∣ a ^ k :=
  fun h => ha (Int.prime_two.dvd_of_dvd_pow h)

/-- A unit `T₀₀` splits off. -/
theorem split_unit {n : ℕ} {S₁ : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)}
    {S : Set (Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)} (h₁ : Covers2 S₁)
    (hins : ∀ c ∈ U8, ∀ F ∈ S₁, ∃ F' ∈ S, LocallyRepresents F' (orthogonalSumFin1 c F) 2)
    (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0)
    (ha : ¬ (2 : ℤ) ∣ T 0 0) : ∃ F ∈ S, LocallyRepresents F T 2 := by
  set a := T 0 0
  set R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => a * reduced T i j
  have hT₂ := oddS_conj T hT
  have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero _)
  have hRs : Rᵀ = R := by
    ext i j
    have := congrFun (congrFun hT i.succ) j.succ
    simp only [Matrix.transpose_apply] at this
    simp only [R, reduced, Matrix.transpose_apply, Matrix.of_apply, this]; ring
  have hdetR : R.det ≠ 0 := by
    have := congrArg Matrix.det hT₂
    rw [det_mul, det_mul, det_transpose, oddS_det, orthogonalSumFin1_det] at this
    intro h0
    rw [h0, mul_zero] at this
    exact hdet (by
      have h2 : (a ^ (n + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ ha0)
      have : (a ^ (n + 1)) ^ 2 * T.det = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h2)
  obtain ⟨F, hF, hFR⟩ := h₁ R hRs hdetR
  obtain ⟨c, hc, hca⟩ := unary a.natAbs a rfl ha0
  obtain ⟨F', hF', h'⟩ := hins c hc F hF
  refine ⟨F', hF', (h'.trans (orthogonal1 hca hFR)).trans ?_⟩
  exact locallyRepresents_conj Nat.prime_two (oddS T) hT₂
      (by rw [oddS_det]; exact not_two_dvd_pow ha _)

/-- An even unimodular leading block splits off. -/
theorem split_block {n : ℕ} {S₀ : Set (Matrix (Fin n) (Fin n) ℤ)}
    {S : Set (Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)} (h₀ : Covers2 S₀)
    (hins : ∀ x ∈ ([(2, 1, 2), (2, 1, 4)] : List (ℤ × ℤ × ℤ)), ∀ F ∈ S₀,
      ∃ F' ∈ S, LocallyRepresents F' (orthogonalSumFin2 (rank2T x) F) 2)
    (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0)
    (ha : (2 : ℤ) ∣ T 0 0) (hc : (2 : ℤ) ∣ T 1 1) (hb : ¬ (2 : ℤ) ∣ T 0 1) :
    ∃ F ∈ S, LocallyRepresents F T 2 := by
  have hδ : ¬ (2 : ℤ) ∣ dlt T := by
    intro h
    apply hb
    have : (2 : ℤ) ∣ T 0 1 * T 0 1 := by
      have e : T 0 1 * T 0 1 = T 0 0 * T 1 1 - dlt T := by simp [dlt]
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_left ha _) h
    exact (Int.prime_two.dvd_or_dvd this).elim id id
  set δ := dlt T
  set R : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => δ * reduced2 T i j
  have hT₂ := evenS_conj T hT
  have hs (i j : Fin (n + 2)) : T j i = T i j := by simpa using congrFun (congrFun hT i) j
  have hRs : Rᵀ = R := by
    ext i j
    simp only [R, reduced2, Matrix.transpose_apply, Matrix.of_apply,
        hs i.succ.succ j.succ.succ]; ring
  have hδ0 : δ ≠ 0 := fun h => hδ (h ▸ dvd_zero _)
  have hdetR : R.det ≠ 0 := by
    have := congrArg Matrix.det hT₂
    rw [det_mul, det_mul, det_transpose, NAry.evenS_det, orthogonalSumFin2_det] at this
    intro h0
    rw [h0, mul_zero] at this
    exact hdet (by
      have h2 : (δ ^ (n + 2)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hδ0)
      have : (δ ^ (n + 2)) ^ 2 * T.det = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h2)
  obtain ⟨F, hF, hFR⟩ := h₀ R hRs hdetR
  have hodd : ¬ (2 : ℤ) ∣ δ ^ 2 * T 0 1 := fun h =>
    (Int.prime_two.dvd_or_dvd h).elim (fun h => not_two_dvd_pow hδ 2 h) hb
  obtain ⟨x, hx, hxE⟩ := even_block (δ ^ 2 * T 0 0) (δ ^ 2 * T 0 1) (δ ^ 2 * T 1 1)
    (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right ha _))
    (by rcases Int.emod_two_eq_zero_or_one (δ ^ 2 * T 0 1) with h | h
        · exact absurd (Int.dvd_of_emod_eq_zero h) hodd
        · exact h)
    (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hc _))
  obtain ⟨F', hF', h'⟩ := hins x hx F hF
  refine ⟨F', hF', (h'.trans (orthogonal2 hxE hFR)).trans ?_⟩
  exact locallyRepresents_conj Nat.prime_two (evenS T) hT₂
      (by rw [NAry.evenS_det]; exact not_two_dvd_pow hδ _)

/-- **The normal forms of rank `n + 2`** cover once they absorb the units, the even unimodular
blocks and their own doubles. -/
theorem covers_step {n : ℕ} {S₀ : Set (Matrix (Fin n) (Fin n) ℤ)}
    {S₁ : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)}
    {S : Set (Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)}
    (h₀ : Covers2 S₀) (h₁ : Covers2 S₁)
    (hins1 : ∀ c ∈ U8, ∀ F ∈ S₁, ∃ F' ∈ S, LocallyRepresents F' (orthogonalSumFin1 c F) 2)
    (hins2 : ∀ x ∈ ([(2, 1, 2), (2, 1, 4)] : List (ℤ × ℤ × ℤ)), ∀ F ∈ S₀,
      ∃ F' ∈ S, LocallyRepresents F' (orthogonalSumFin2 (rank2T x) F) 2)
    (hdbl : ∀ F ∈ S, ∃ F' ∈ S, LocallyRepresents F' ((2 : ℤ) • F) 2) : Covers2 S := by
  suffices H : ∀ N : ℕ, ∀ T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ, Tᵀ = T → ¬ (2 : ℤ) ^ N ∣ T.det →
      ∃ F ∈ S, LocallyRepresents F T 2 by
    intro T hT hdet
    refine H T.det.natAbs T hT fun h => ?_
    have h1 := Int.natAbs_le_of_dvd_ne_zero h hdet
    have h2 : T.det.natAbs < 2 ^ T.det.natAbs := Nat.lt_two_pow_self
    rw [Int.natAbs_pow] at h1
    simp at h1
    omega
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro T hT hN
  have hdet : T.det ≠ 0 := fun h => hN (h ▸ dvd_zero _)
  have perm (σ : Equiv.Perm (Fin (n + 2))) (h : ∃ F ∈ S, LocallyRepresents F (T.submatrix σ σ) 2) :
      ∃ F ∈ S, LocallyRepresents F T 2 := by
    obtain ⟨F, hF, h⟩ := h
    exact ⟨F, hF, h.trans (locallyRepresents_perm T σ)⟩
  have hsub (σ : Equiv.Perm (Fin (n + 2))) : (T.submatrix σ σ)ᵀ = T.submatrix σ σ := by
    rw [Matrix.transpose_submatrix, hT]
  have hdsub (σ : Equiv.Perm (Fin (n + 2))) : (T.submatrix σ σ).det ≠ 0 := by
    rw [det_submatrix_equiv_self]; exact hdet
  by_cases hodd : ∃ i, ¬ (2 : ℤ) ∣ T i i
  · obtain ⟨i, hi⟩ := hodd
    exact perm (Equiv.swap 0 i) (split_unit h₁ hins1 _ (hsub _) (hdsub _) (by simpa using hi))
  push Not at hodd
  by_cases hoff : ∃ i j, ¬ (2 : ℤ) ∣ T i j
  · obtain ⟨i, j, hij⟩ := hoff
    have hne : i ≠ j := fun h => hij (h ▸ hodd i)
    obtain ⟨σ, h0, h1⟩ := exists_perm01 i j hne
    refine perm σ (split_block h₀ hins2 _ (hsub _) (hdsub _) ?_ ?_ ?_)
    · simpa [h0] using hodd i
    · simpa [h1] using hodd j
    · simpa [h0, h1] using hij
  push Not at hoff
  choose T₁ hT₁ using hoff
  have hTT : T = (2 : ℤ) • Matrix.of T₁ := by ext i j; simp [hT₁]
  have hT₁s : (Matrix.of T₁)ᵀ = Matrix.of T₁ := by
    ext i j
    have := congrFun (congrFun hT i) j
    simp only [Matrix.transpose_apply, hT₁] at this
    exact mul_left_cancel₀ two_ne_zero this
  have hdet' : T.det = 2 ^ (n + 2) * (Matrix.of T₁).det := by
    rw [hTT, det_smul, Fintype.card_fin]
  rw [hdet'] at hN
  have hNn : n + 2 ≤ N := by
    by_contra hlt
    exact hN ((pow_dvd_pow 2 (by omega : N ≤ n + 2)).mul_right _)
  have h' : ¬ (2 : ℤ) ^ (N - (n + 2)) ∣ (Matrix.of T₁).det := fun ⟨t, ht⟩ =>
    hN ⟨t, by rw [ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hNn]⟩
  obtain ⟨F, hF, hF₁⟩ := ih (N - (n + 2)) (by omega) _ hT₁s h'
  obtain ⟨F', hF', h₂⟩ := hdbl F hF
  refine ⟨F', hF', h₂.trans ?_⟩
  rw [hTT]
  exact LocallyRepresents.smul_two hF₁

/-! ### Binaries and ternaries -/

/-- The binary normal forms. -/
def S2 : Set (Matrix (Fin 2) (Fin 2) ℤ) := {M | ∃ x ∈ NF2, M = rank2T x}

/-- The ternary normal forms. -/
def S3 : Set (Matrix (Fin 3) (Fin 3) ℤ) := {M | ∃ g ∈ NF3, M = g.toMatrix}

theorem covers_S2 : Covers2 S2 := by
  intro T hT hdet
  have h10 : T 1 0 = T 0 1 := by simpa using congrFun (congrFun hT 0) 1
  have hTb : T = rank2 (T 0 0) (T 0 1) (T 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rank2, h10]
  rw [det_fin_two, h10] at hdet
  obtain ⟨x, hx, h⟩ :=
      rank2_normalForm' (T 0 0) (T 0 1) (T 1 1) (by rw [mul_comm (T 0 1)]; exact hdet)
  exact ⟨_, ⟨x, hx, rfl⟩, hTb ▸ h⟩

theorem covers_S3 : Covers2 S3 := by
  intro T hT hdet
  have h := Form3.toMatrix_ofMatrix (G := T) hT
  have hg : (Form3.ofMatrix T).det ≠ 0 := by rw [← Form3.det_toMatrix, h]; exact hdet
  obtain ⟨g₀, hg₀, h₀⟩ :=
      rank3_normalForm (Form3.ofMatrix T).det.natAbs (Form3.ofMatrix T) fun h' => by
    have h1 := Int.natAbs_le_of_dvd_ne_zero h' hg
    have h2 : (Form3.ofMatrix T).det.natAbs < 2 ^ (Form3.ofMatrix T).det.natAbs :=
        Nat.lt_two_pow_self
    rw [Int.natAbs_pow] at h1
    simp at h1
    omega
  exact ⟨_, ⟨g₀, hg₀, rfl⟩, h ▸ h₀⟩

theorem U8_length : U8.length = 8 := rfl

end KimKimOh.TwoAdicN
