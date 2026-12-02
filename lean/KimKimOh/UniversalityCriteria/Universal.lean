import KimKimOh.UniversalityCriteria.Rows12
import Mathlib.NumberTheory.SumFourSquares

/-!
# One lattice for each row: a universal complement

For each row of Table 1 there is a lattice whose exceptions among the ternary lattices are exactly
the row (`exists_testRow3_host`). The paper obtains such a lattice from the finiteness theorem of
Kim, Kim and Oh; here it is constructed, so that theorem is not needed.

It suffices to find, for `t ≥ 2`, one lattice `K*` of minimum at least `t` that represents every
lattice of rank at most 3 and minimum at least `t` (`exists_universal_compl`): the complements of
the covers of Lemmas 3.1 and 3.2 have rank at most 3, so `W ⊥ K*` represents whatever a member
`W ⊥ K` of the family represents.

* A reduced ternary form is diagonally dominant: with `σ` the sign of `w`,

    `Γ(a, b, c; u, v, w) = Σ_k c_k ℓ_kᵀ ℓ_k`,  `ℓ = e₁, e₂, e₃, e₁ + e₂, e₁ + e₃, e₂ + σ e₃`,

  with `c = (a - u - v, b - u - |w|, c - v - |w|, u, v, |w|) ≥ 0` (`bilinearForm_eq_sixForm`).
* Truncate each coefficient: `c'_k = c_k` if `c_k < s + t`, and `c'_k = s` otherwise (`trunc`),
  with `s = t + 1`. Then `c_k - c'_k` is `0` or at least `t`. The form `Σ_k c'_k ℓ_kᵀ ℓ_k` still
  has minimum at least `t` (`sixForm_trunc_ge`: a truncated term with `ℓ_k(y) ≠ 0` is at least
  `s`; otherwise the value is unchanged), so it is the Gram form of a lattice, the *core*, whose
  entries are bounded by `3 (s + t)` (`exists_core`). The vectors of the core of norm below `s`
  have the same pairings as in the original lattice, so the core contains `A₂` only if the
  lattice does.
* By Lagrange's four-square theorem, `Λ_t = ⟨t, t, t, t, t, t + 1, …, 2t - 1⟩` represents `0` and
  every integer `N ≥ t` (`exists_lam`); six orthogonal copies (`lam6`) take the six terms
  `(c_k - c'_k) ℓ_kᵀ ℓ_k`. So the lattice lies in `core ⊥ Λ_t⁶`.
* There are finitely many cores (`finite_bounded`); a lattice `K₁` representing all of them
  (`exists_common_host`) gives `K* = K₁ ⊥ Λ_t⁶`.

The same construction with complements required to contain no `A₂` (`ComplP t True`) gives row 2.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

/-! ### Diagonal lattices -/

theorem diagonalLattice_bilinearForm {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℤ)
    (hd : ∀ i, 0 < d i)
    (x y : ι → ℤ) : (diagonalLattice d hd).bilinearForm x y = ∑ i, d i * x i * y i := by
  simp only [bilinearForm, diagonalLattice, mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A diagonal lattice with entries at least `t` has minimum at least `t`. -/
theorem minimumGe_diagonalLattice {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℤ}
    (ht : 0 < t) (d : ι → ℤ)
    (hd : ∀ i, t ≤ d i) : MinimumGe t (diagonalLattice d fun i => lt_of_lt_of_le ht (hd i)) := by
  intro y hy
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  rw [quadraticForm, diagonalLattice_bilinearForm]
  have hterm : ∀ j, 0 ≤ d j * y j * y j := fun j => by
    have := mul_nonneg (ht.le.trans (hd j)) (mul_self_nonneg (y j))
    rwa [← mul_assoc] at this
  have h1 : d i * y i * y i ≤ ∑ j, d j * y j * y j :=
    Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
  have h2 := mul_le_mul_of_nonneg_left (one_le_sq hi) (ht.le.trans (hd i))
  have e : d i * y i * y i = d i * y i ^ 2 := by ring
  rw [e] at h1
  linarith [hd i]

/-- A diagonal lattice with entries at least 2 contains no copy of `A₂`: a root is `±eᵢ` with
`dᵢ = 2`, so its pairings are even. -/
theorem not_represents_A2_diagonalLattice {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℤ)
    (hd : ∀ i, 2 ≤ d i) :
    ¬ (diagonalLattice d fun i => lt_of_lt_of_le two_pos (hd i)).Represents rootA2 := by
  intro h
  rw [represents_iff_vectors] at h
  obtain ⟨x, hx⟩ := h
  have h00 := hx 0 0
  have h01 := hx 0 1
  rw [diagonalLattice_bilinearForm, rootA2_gram] at h00 h01
  have h00' : ∑ i, d i * x 0 i * x 0 i = 2 := h00
  have h01' : ∑ i, d i * x 0 i * x 1 i = -1 := h01
  have hterm : ∀ j, 0 ≤ d j * x 0 j * x 0 j := fun j => by
    have := mul_nonneg (by linarith [hd j] : (0 : ℤ) ≤ d j) (mul_self_nonneg (x 0 j))
    rwa [← mul_assoc] at this
  have hdvd : ∀ i, (2 : ℤ) ∣ d i * x 0 i * x 1 i := by
    intro i
    by_cases hi : x 0 i = 0
    · simp [hi]
    · have h1 : d i * x 0 i * x 0 i ≤ 2 := by
        rw [← h00']
        exact Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
      have h2 := mul_le_mul_of_nonneg_left (one_le_sq hi) (by linarith [hd i] : (0 : ℤ) ≤ d i)
      have e : d i * x 0 i * x 0 i = d i * x 0 i ^ 2 := by ring
      have hdi : d i = 2 := by linarith [hd i]
      rw [hdi]
      exact ⟨x 0 i * x 1 i, by ring⟩
  have h2 : (2 : ℤ) ∣ ∑ i, d i * x 0 i * x 1 i := Finset.dvd_sum fun i _ => hdvd i
  rw [h01'] at h2
  omega

/-! ### The complements -/

/-- The complements of a family: minimum at least `t` and, if `F` holds, no copy of `A₂`. -/
def ComplP {ι : Type*} [Fintype ι] (t : ℤ) (F : Prop) (K : GramLattice ι) : Prop :=
  MinimumGe t K ∧ (F → ¬ K.Represents rootA2)

theorem ComplP.orthogonalSum {ι κ : Type*} [Fintype ι] [Fintype κ] {t : ℤ} {F : Prop} (ht : 2 ≤ t)
    {K : GramLattice ι} {K' : GramLattice κ} (h : ComplP t F K) (h' : ComplP t F K') :
    ComplP t F (K.orthogonalSum K') := by
  refine ⟨h.1.orthogonalSum h'.1, fun hF hrep => ?_⟩
  rcases represents_A2_orthogonalSum (h.1.noUnit ht) (h'.1.noUnit ht) hrep with h1 | h1
  · exact h.2 hF h1
  · exact h'.2 hF h1

theorem ComplP.of_isometric {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {t : ℤ} {F : Prop} {K : GramLattice ι} {K' : GramLattice κ} (h : ComplP t F K)
    (hiso : K.Isometric K') : ComplP t F K' :=
  ⟨h.1.of_isometric hiso, fun hF hrep => h.2 hF (hiso.represents.trans hrep)⟩

theorem ComplP.orthogonalSumFin {a b : ℕ} {t : ℤ} {F : Prop} (ht : 2 ≤ t) {K : GramLattice (Fin a)}
    {K' : GramLattice (Fin b)} (h : ComplP t F K) (h' : ComplP t F K') :
    ComplP t F (orthogonalSumFin K K') :=
  (h.orthogonalSum ht h').of_isometric (isometric_orthogonalSumFin K K')

theorem complP_diagonalLattice {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℤ}
    (ht : 2 ≤ t) (F : Prop)
    (d : ι → ℤ) (hd : ∀ i, t ≤ d i) :
    ComplP t F (diagonalLattice d fun i => lt_of_lt_of_le (by linarith : (0 : ℤ) < t) (hd i)) :=
  ⟨minimumGe_diagonalLattice (by linarith) d hd, fun _ =>
    not_represents_A2_diagonalLattice d fun i => ht.trans (hd i)⟩

theorem complP_rank_zero (t : ℤ) (F : Prop) (K : GramLattice (Fin 0)) : ComplP t F K :=
  ⟨minimumGe_rank_zero t K, fun _ => not_represents_of_rank_lt K rootA2 (by norm_num)⟩

/-! ### Integers represented by `Λ_t` -/

/-- The diagonal entries of `Λ_t`: four times `t`, then `t, t + 1, …, 2t - 1`. -/
def lamW (t : ℤ) : Fin 4 ⊕ Fin t.toNat → ℤ :=
  Sum.elim (fun _ => t) fun r => t + ((r : ℕ) : ℤ)

theorem le_lamW (t : ℤ) (j : Fin 4 ⊕ Fin t.toNat) : t ≤ lamW t j := by
  rcases j with j | j
  · exact le_rfl
  · simp [lamW]

/-- **`Λ_t` represents `0` and every integer `N ≥ t`**, by Lagrange's four-square theorem:
`N = t (a² + b² + c² + d²) + (t + r)` with `0 ≤ r < t`. -/
theorem exists_lam {t : ℤ} (ht : 1 ≤ t) {N : ℤ} (hN : N = 0 ∨ t ≤ N) :
    ∃ g : Fin 4 ⊕ Fin t.toNat → ℤ, ∑ j, lamW t j * g j * g j = N := by
  rcases hN with rfl | hN
  · exact ⟨0, by simp⟩
  · have hq : 0 ≤ (N - t) / t := Int.ediv_nonneg (by linarith) (by linarith)
    have hr0 := Int.emod_nonneg (N - t) (by linarith : t ≠ 0)
    have hrt := Int.emod_lt_of_pos (N - t) (by linarith : 0 < t)
    have hdiv := Int.mul_ediv_add_emod (N - t) t
    obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares ((N - t) / t).toNat
    have h1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (N - t) / t := by
      have := congrArg (Nat.cast : ℕ → ℤ) habcd
      push_cast at this
      rw [this]
      exact Int.toNat_of_nonneg hq
    let r : Fin t.toNat := ⟨((N - t) % t).toNat, by omega⟩
    refine ⟨Sum.elim ![(a : ℤ), b, c, d] fun j => if j = r then 1 else 0, ?_⟩
    have h2 : ∑ j : Fin t.toNat, (t + ((j : ℕ) : ℤ)) * (if j = r then (1 : ℤ) else 0) *
        (if j = r then (1 : ℤ) else 0) = t + (N - t) % t := by
      rw [Finset.sum_eq_single r]
      · simp only [ite_true, mul_one, r]
        rw [Int.toNat_of_nonneg hr0]
      · intro j _ hj
        simp [hj]
      · simp
    have h3 : ∑ i : Fin 4, t * ![(a : ℤ), b, c, d] i * ![(a : ℤ), b, c, d] i =
        t * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
      simp [Fin.sum_univ_four]
      ring
    rw [Fintype.sum_sum_type]
    simp only [lamW, Sum.elim_inl, Sum.elim_inr]
    rw [h3, h2, h1]
    linarith

/-- Six orthogonal copies of `Λ_t`. -/
def lam6 (t : ℤ) (ht : 1 ≤ t) : GramLattice (Fin 6 × (Fin 4 ⊕ Fin t.toNat)) :=
  diagonalLattice (fun p => lamW t p.2) fun p => lt_of_lt_of_le (by linarith) (le_lamW t p.2)

theorem complP_lam6 {t : ℤ} (ht : 2 ≤ t) (ht1 : 1 ≤ t) (F : Prop) : ComplP t F (lam6 t ht1) :=
  complP_diagonalLattice ht F (fun p : Fin 6 × (Fin 4 ⊕ Fin t.toNat) => lamW t p.2) fun p =>
    le_lamW t p.2

/-! ### The six rank-1 terms of a reduced form -/

/-- The linear forms `y₁, y₂, y₃, y₁ + y₂, y₁ + y₃, y₂ + σ y₃`. -/
def Lf (σ : ℤ) : Fin 6 → (Fin 3 → ℤ) → ℤ :=
  ![fun y => y 0, fun y => y 1, fun y => y 2, fun y => y 0 + y 1, fun y => y 0 + y 2,
    fun y => y 1 + σ * y 2]

/-- The bilinear form `Σ_k c_k ℓ_k(x) ℓ_k(y)`. -/
def sixForm (σ : ℤ) (c : Fin 6 → ℤ) (x y : Fin 3 → ℤ) : ℤ :=
  ∑ k, c k * Lf σ k x * Lf σ k y

/-- A lattice with Gram matrix `Σ_k c_k ℓ_kᵀ ℓ_k` has pairing `sixForm σ c`. -/
theorem bilinearForm_eq_sixForm (T : GramLattice (Fin 3)) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (c : Fin 6 → ℤ)
    (hT : T.gram = !![c 0 + c 3 + c 4, c 3, c 4; c 3, c 1 + c 3 + c 5, σ * c 5;
      c 4, σ * c 5, c 2 + c 4 + c 5]) (x y : Fin 3 → ℤ) : T.bilinearForm x y = sixForm σ c x y := by
  simp only [bilinearForm, hT, sixForm, Lf, dotProduct, mulVec, Fin.sum_univ_three,
      Fin.sum_univ_six]
  simp
  rcases hσ with rfl | rfl <;> ring

theorem sixForm_add (σ : ℤ) (c c' N : Fin 6 → ℤ) (h : ∀ k, c' k + N k = c k) (x y : Fin 3 → ℤ) :
    sixForm σ c' x y + sixForm σ N x y = sixForm σ c x y := by
  simp only [sixForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h k]
  ring

/-- The coefficient `c` truncated: `c` if `c < s + t`, and `s` otherwise. -/
def trunc (t s c : ℤ) : ℤ := if c < s + t then c else s

theorem trunc_cases (t s c : ℤ) : trunc t s c = c ∨ (trunc t s c = s ∧ s + t ≤ c) := by
  unfold trunc
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, not_lt.mp h⟩

theorem trunc_bounds {t s c : ℤ} (ht : 0 < t) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    0 ≤ trunc t s c ∧ trunc t s c < s + t ∧ (c - trunc t s c = 0 ∨ t ≤ c - trunc t s c) := by
  rcases trunc_cases t s c with h | ⟨h, h'⟩
  · unfold trunc at h ⊢
    split_ifs at h ⊢ with hlt
    · exact ⟨hc, hlt, Or.inl (sub_self c)⟩
    · omega
  · rw [h]
    exact ⟨hs, by linarith, Or.inr (by linarith)⟩

/-- **Truncation keeps the minimum.** If `Σ_k c_k ℓ_k(y)² ≥ t`, then
`Σ_k c'_k ℓ_k(y)² ≥ t`: a truncated term with `ℓ_k(y) ≠ 0` is at least `s ≥ t`, and otherwise
the sum is unchanged. -/
theorem sixForm_trunc_ge {t s σ : ℤ} (ht : 0 < t) (hts : t ≤ s) (c : Fin 6 → ℤ)
    (hc : ∀ k, 0 ≤ c k) (y : Fin 3 → ℤ) (hy : t ≤ sixForm σ c y y) :
    t ≤ sixForm σ (fun k => trunc t s (c k)) y y := by
  have hs : 0 ≤ s := ht.le.trans hts
  have hp : ∀ k, 0 ≤ trunc t s (c k) * Lf σ k y * Lf σ k y := fun k => by
    have := mul_nonneg (trunc_bounds ht hs (hc k)).1 (mul_self_nonneg (Lf σ k y))
    rwa [← mul_assoc] at this
  have hpq : ∀ k, trunc t s (c k) * Lf σ k y * Lf σ k y = c k * Lf σ k y * Lf σ k y ∨
      t ≤ trunc t s (c k) * Lf σ k y * Lf σ k y := by
    intro k
    rcases trunc_cases t s (c k) with h | ⟨h, -⟩
    · exact Or.inl (by rw [h])
    · by_cases h0 : Lf σ k y = 0
      · exact Or.inl (by rw [h0]; ring)
      · right
        have := mul_le_mul_of_nonneg_left (one_le_sq h0) hs
        have e : trunc t s (c k) * Lf σ k y * Lf σ k y = s * Lf σ k y ^ 2 := by rw [h]; ring
        rw [e]
        linarith
  by_cases hall : ∀ k, trunc t s (c k) * Lf σ k y * Lf σ k y = c k * Lf σ k y * Lf σ k y
  · have e : sixForm σ (fun k => trunc t s (c k)) y y = sixForm σ c y y :=
      Finset.sum_congr rfl fun k _ => hall k
    rw [e]
    exact hy
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    exact ((hpq k).resolve_left hk).trans
      (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ k))

/-- **Short vectors of the truncated form.** If `Σ_k c'_k ℓ_k(x)² < s`, the pairings of `x` are
unchanged by the truncation: `ℓ_k(x) = 0` for every truncated `k`. -/
theorem sixForm_trunc_eq {t s σ : ℤ} (ht : 0 < t) (hts : t ≤ s) (c : Fin 6 → ℤ)
    (hc : ∀ k, 0 ≤ c k) (x y : Fin 3 → ℤ)
    (hx : sixForm σ (fun k => trunc t s (c k)) x x < s) :
    sixForm σ c x y = sixForm σ (fun k => trunc t s (c k)) x y := by
  have hs : 0 ≤ s := ht.le.trans hts
  have hp : ∀ k, 0 ≤ trunc t s (c k) * Lf σ k x * Lf σ k x := fun k => by
    have := mul_nonneg (trunc_bounds ht hs (hc k)).1 (mul_self_nonneg (Lf σ k x))
    rwa [← mul_assoc] at this
  refine Finset.sum_congr rfl fun k _ => ?_
  show c k * Lf σ k x * Lf σ k y = trunc t s (c k) * Lf σ k x * Lf σ k y
  rcases trunc_cases t s (c k) with h | ⟨h, -⟩
  · rw [h]
  · have h1 : trunc t s (c k) * Lf σ k x * Lf σ k x < s :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ k)) hx
    have h0 : Lf σ k x = 0 := by
      by_contra h0
      have := mul_le_mul_of_nonneg_left (one_le_sq h0) hs
      have e : trunc t s (c k) * Lf σ k x * Lf σ k x = s * Lf σ k x ^ 2 := by rw [h]; ring
      rw [e] at h1
      linarith
    rw [h0]
    ring

/-! ### A ternary form positive on the integers is a lattice -/

/-- The quadratic form of `Γ(a, b, c; u, v, w)`. -/
def rank3Form (a b c u v w : ℤ) (y : Fin 3 → ℤ) : ℤ :=
  a * y 0 * y 0 + b * y 1 * y 1 + c * y 2 * y 2 + 2 * u * y 0 * y 1 + 2 * v * y 0 * y 2 +
    2 * w * y 1 * y 2

/-- If `Γ(a, b, c; u, v, w)` is positive at every nonzero integer vector, its leading minors are
positive: evaluate at `e₁`, at `(-u, a, 0)` and at the last column of the adjugate. -/
theorem exists_ofGram3_of_pos (a b c u v w : ℤ)
    (hpos : ∀ y : Fin 3 → ℤ, y ≠ 0 → 0 < rank3Form a b c u v w y) :
    ∃ S : GramLattice (Fin 3), S.gram = !![a, u, v; u, b, w; v, w, c] := by
  have ha : 0 < a := by
    have h := hpos ![1, 0, 0] fun h => by simpa using congrFun h 0
    have e : rank3Form a b c u v w ![1, 0, 0] = a := by simp [rank3Form]
    rwa [e] at h
  have hδ : 0 < a * b - u * u := by
    have h := hpos ![-u, a, 0] fun h => ha.ne' (by simpa using congrFun h 1)
    have e : rank3Form a b c u v w ![-u, a, 0] = a * (a * b - u * u) := by
      simp [rank3Form]
      ring
    rw [e] at h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hc)]
  have hD : 0 < a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u := by
    have h := hpos ![u * w - b * v, u * v - a * w, a * b - u * u] fun h =>
      hδ.ne' (by simpa using congrFun h 2)
    have e : rank3Form a b c u v w ![u * w - b * v, u * v - a * w, a * b - u * u] =
        (a * b - u * u) * (a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u) := by
      simp [rank3Form]
      ring
    rw [e] at h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hδ.le (neg_nonneg.mpr hc)]
  exact ⟨ofGram3 a b c u v w ha hδ hD, rfl⟩

/-! ### The core of a reduced lattice -/

theorem bilinearForm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (L : GramLattice ι) (i j : ι) :
    L.bilinearForm (Pi.single i 1) (Pi.single j 1) = L.gram i j := by
  simp [bilinearForm, dotProduct, mulVec, Pi.single_apply]

/-- The pairing in `Λ_t⁶` of the images of `x` and `y`, when the `k`-th copy carries a vector
`g k` of norm `N k`. -/
theorem lam6_bilinearForm {t : ℤ} (ht : 1 ≤ t) (σ : ℤ) (N : Fin 6 → ℤ)
    (g : Fin 6 → Fin 4 ⊕ Fin t.toNat → ℤ) (hg : ∀ k, ∑ j, lamW t j * g k j * g k j = N k)
    (x y : Fin 3 → ℤ) :
    (lam6 t ht).bilinearForm (fun p => Lf σ p.1 x * g p.1 p.2) (fun p => Lf σ p.1 y * g p.1 p.2) =
      sixForm σ N x y := by
  rw [lam6, diagonalLattice_bilinearForm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hg k, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The core.** Let `T` have Gram matrix `Σ_k c_k ℓ_kᵀ ℓ_k` with `c ≥ 0` and minimum at least
`t`, and let `t ≤ s`. The truncated form is the Gram form of a lattice `core` with entries bounded
by `3 (s + t)` and minimum at least `t`; the vectors of `core` of norm below `s` have the same
pairings in `T`; and `core ⊥ Λ_t⁶` represents `T`. -/
theorem exists_core {t s : ℤ} (ht : 1 ≤ t) (hts : t ≤ s) (T : GramLattice (Fin 3)) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (c : Fin 6 → ℤ) (hc : ∀ k, 0 ≤ c k)
    (hT : T.gram = !![c 0 + c 3 + c 4, c 3, c 4; c 3, c 1 + c 3 + c 5, σ * c 5;
      c 4, σ * c 5, c 2 + c 4 + c 5]) (hmin : MinimumGe t T) :
    ∃ core : GramLattice (Fin 3), (∀ i j, |core.gram i j| ≤ 3 * (s + t)) ∧ MinimumGe t core ∧
      (∀ x y, core.quadraticForm x < s → T.bilinearForm x y = core.bilinearForm x y) ∧
      (core.orthogonalSum (lam6 t ht)).Represents T := by
  have ht0 : 0 < t := by linarith
  have hs : 0 ≤ s := ht0.le.trans hts
  set c' : Fin 6 → ℤ := fun k => trunc t s (c k) with hc'
  have hb : ∀ k, 0 ≤ c' k ∧ c' k < s + t := fun k =>
    ⟨(trunc_bounds ht0 hs (hc k)).1, (trunc_bounds ht0 hs (hc k)).2.1⟩
  have hQ : ∀ y : Fin 3 → ℤ, y ≠ 0 → t ≤ sixForm σ c' y y := fun y hy =>
    sixForm_trunc_ge ht0 hts c hc y (by rw [← bilinearForm_eq_sixForm T hσ c hT]; exact hmin y hy)
  -- the core
  have hform : ∀ y : Fin 3 → ℤ, rank3Form (c' 0 + c' 3 + c' 4) (c' 1 + c' 3 + c' 5)
      (c' 2 + c' 4 + c' 5) (c' 3) (c' 4) (σ * c' 5) y = sixForm σ c' y y := by
    intro y
    simp only [rank3Form, sixForm, Lf, Fin.sum_univ_six]
    simp
    rcases hσ with rfl | rfl <;> ring
  obtain ⟨core, hcore⟩ := exists_ofGram3_of_pos (c' 0 + c' 3 + c' 4) (c' 1 + c' 3 + c' 5)
    (c' 2 + c' 4 + c' 5) (c' 3) (c' 4) (σ * c' 5) fun y hy => by
      rw [hform]
      linarith [hQ y hy]
  have hbf : ∀ x y, core.bilinearForm x y = sixForm σ c' x y :=
      bilinearForm_eq_sixForm core hσ c' hcore
  refine ⟨core, ?_, fun y hy => by rw [quadraticForm, hbf]; exact hQ y hy, fun x y hx => ?_, ?_⟩
  · -- the entries are bounded
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    have h4 := hb 4
    have h5 := hb 5
    intro i j
    rw [hcore, abs_le]
    fin_cases i <;> fin_cases j <;> rcases hσ with rfl | rfl <;> simp <;> constructor <;> linarith
  · rw [bilinearForm_eq_sixForm T hσ c hT, hbf]
    exact sixForm_trunc_eq ht0 hts c hc x y (by rw [← hbf]; exact hx)
  · -- the representation
    have hN : ∀ k, c k - c' k = 0 ∨ t ≤ c k - c' k := fun k => (trunc_bounds ht0 hs (hc k)).2.2
    choose g hg using fun k => exists_lam ht (hN k)
    rw [represents_orthogonalSum_iff]
    refine ⟨fun i => Pi.single i 1, fun i p => Lf σ p.1 (Pi.single i 1) * g p.1 p.2,
      fun i j => ?_⟩
    rw [hbf, lam6_bilinearForm ht σ (fun k => c k - c' k) g hg,
      sixForm_add σ c c' _ (fun k => by ring),
      ← bilinearForm_eq_sixForm T hσ c hT, bilinearForm_single]

/-! ### Finitely many cores -/

/-- There are finitely many ternary lattices with bounded Gram entries. -/
theorem finite_bounded (B : ℤ) : {S : GramLattice (Fin 3) | ∀ i j, |S.gram i j| ≤ B}.Finite := by
  have h1 : {G : Fin 3 → Fin 3 → ℤ | ∀ i j, |G i j| ≤ B}.Finite := by
    have hsub : {G : Fin 3 → Fin 3 → ℤ | ∀ i j, |G i j| ≤ B} ⊆
        Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-B) B :=
      fun G hG i _ j _ => abs_le.mp (hG i j)
    exact (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub
  exact Set.Finite.preimage (f := fun S : GramLattice (Fin 3) => (S.gram : Fin 3 → Fin 3 → ℤ))
    (fun S _ S' _ h => GramLattice.ext h) h1

/-! ### The universal complement -/

/-- A ternary complement lies in `K₁ ⊥ Λ_t⁶` as soon as `K₁` represents the cores. -/
theorem represents_of_cores {t : ℤ} (ht : 2 ≤ t) (ht1 : 1 ≤ t) (F : Prop) {m₁ : ℕ}
    (K₁ : GramLattice (Fin m₁))
    (hcore : ∀ S : GramLattice (Fin 3), (∀ i j, |S.gram i j| ≤ 3 * (t + 1 + t)) →
      ComplP t F S → K₁.Represents S)
    (S : GramLattice (Fin 3)) (hS : ComplP t F S) :
        (K₁.orthogonalSum (lam6 t ht1)).Represents S := by
  obtain ⟨a, b, c, u, v, w, T, hiso, hT, -, -, hab, hbc, hu, hu', hv, hv', hw, hw', -⟩ :=
    exists_reduced3 S
  have hTP : ComplP t F T := hS.of_isometric hiso
  -- the six coefficients
  obtain ⟨σ, hσ, hσw⟩ := exists_sign w
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hn : 2 * (σ * w) ≤ b := by rcases hσ with rfl | rfl <;> linarith
  let cv : Fin 6 → ℤ := ![a - u - v, b - u - σ * w, c - v - σ * w, u, v, σ * w]
  have hc : ∀ k, 0 ≤ cv k := by
    intro k
    fin_cases k <;> simp [cv] <;> linarith
  have hT' : T.gram = !![cv 0 + cv 3 + cv 4, cv 3, cv 4; cv 3, cv 1 + cv 3 + cv 5, σ * cv 5;
      cv 4, σ * cv 5, cv 2 + cv 4 + cv 5] := by
    rw [hT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cv] <;> first | ring1 | linear_combination (-w) * hσσ
  obtain ⟨core, hbd, hmin, hagree, hrep⟩ :=
    exists_core ht1 (by linarith : t ≤ t + 1) T hσ cv hc hT' hTP.1
  -- the core is a complement: it contains `A₂` only if `T` does
  have hcoreP : ComplP t F core := by
    refine ⟨hmin, fun hF hA => hTP.2 hF ?_⟩
    rw [represents_iff_vectors] at hA ⊢
    obtain ⟨x, hx⟩ := hA
    refine ⟨x, fun i j => ?_⟩
    have h2 : core.quadraticForm (x i) = 2 := by
      rw [quadraticForm, hx, rootA2_gram]
      fin_cases i <;> rfl
    rw [hagree _ _ (by linarith), hx]
  exact ((Represents.orthogonalSum_left (hcore core hbd hcoreP) _).trans hrep).trans
    hiso.symm.represents

/-- A finite type is in bijection with some `Fin n`. -/
theorem exists_equiv_fin (α : Type*) [Fintype α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) :=
  ⟨_, ⟨Fintype.equivFin α⟩⟩

/-- **A universal complement.** For `t ≥ 2` there is a lattice `K*` of minimum at least `t`
(without a copy of `A₂`, if `F`) representing every lattice of rank at most 3 and minimum at least
`t` (without a copy of `A₂`, if `F`). -/
theorem exists_universal_compl (t : ℤ) (ht : 2 ≤ t) (F : Prop) :
    ∃ (m : ℕ) (K : GramLattice (Fin m)), ComplP t F K ∧
      ∀ (k : ℕ) (S : GramLattice (Fin k)), k ≤ 3 → ComplP t F S → K.Represents S := by
  have ht1 : 1 ≤ t := by linarith
  -- one lattice for all the cores
  have hfin : {S : GramLattice (Fin 3) | (∀ i j, |S.gram i j| ≤ 3 * (t + 1 + t)) ∧
      ComplP t F S}.Finite := (finite_bounded _).subset fun S hS => hS.1
  obtain ⟨m₁, K₁, hK₁, hrep₁⟩ := exists_common_host (standardLattice 0) (fun _ K => ComplP t F K)
    (fun _ _ _ _ h h' => h.orthogonalSumFin ht h') ⟨0, standardLattice 0, complP_rank_zero t F _⟩
    hfin.toFinset.toList fun S hS =>
      ⟨3, S, (hfin.mem_toFinset.mp (Finset.mem_toList.mp hS)).2, represents_orthogonalSum_right _ S⟩
  have hcore : ∀ S : GramLattice (Fin 3), (∀ i j, |S.gram i j| ≤ 3 * (t + 1 + t)) →
      ComplP t F S → K₁.Represents S := fun S hb hS =>
    (isometric_standard_zero K₁).represents.trans
      (hrep₁ S (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr ⟨hb, hS⟩)))
  -- the complement `K₁ ⊥ Λ_t⁶`, indexed by `Fin`
  have hΛ : ComplP t F (lam6 t ht1) := complP_lam6 ht ht1 F
  obtain ⟨n, ⟨e⟩⟩ := exists_equiv_fin (Fin m₁ ⊕ Fin 6 × (Fin 4 ⊕ Fin t.toNat))
  have hiso := isometric_reindex (K₁.orthogonalSum (lam6 t ht1)) e
  refine ⟨n, (K₁.orthogonalSum (lam6 t ht1)).reindex e,
      (hK₁.orthogonalSum ht hΛ).of_isometric hiso, ?_⟩
  -- lattices of rank at most 3: add a summand `⟨t, …, t⟩`
  intro k S hk hS
  have hpad : ComplP t F (diagonalLattice (fun _ : Fin (3 - k) => t) fun _ => by linarith) :=
    complP_diagonalLattice ht F _ fun _ => le_rfl
  have he₃ : Nonempty (Fin k ⊕ Fin (3 - k) ≃ Fin 3) :=
    ⟨finSumFinEquiv.trans (finCongr (by omega))⟩
  obtain ⟨e₃⟩ := he₃
  have h3 := represents_of_cores ht ht1 F K₁ hcore _
    ((hS.orthogonalSum ht hpad).of_isometric (isometric_reindex _ e₃))
  rw [represents_reindex_iff] at h3
  exact hiso.symm.represents.trans (h3.trans (represents_orthogonalSum_left S _))

/-! ### One lattice for each row -/

/-- From the cover and the exclusion of a family: one lattice whose exceptions among the ternary
lattices are exactly the lattices isometric to a member of `D`. -/
theorem testRow3_host_of {n : ℕ} (W : GramLattice (Fin n)) (t : ℤ) (ht : 2 ≤ t) (F : Prop)
    (D : List (GramLattice (Fin 3)))
    (hcover : ∀ T : GramLattice (Fin 3), (∃ M ∈ D, T.Isometric M) ∨
      ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ ComplP t F K ∧ (W.orthogonalSum K).Represents T)
    (hexcl : ∀ M ∈ D, ∀ (m : ℕ) (K : GramLattice (Fin m)), ComplP t F K →
      ¬ (W.orthogonalSum K).Represents M) :
    ∃ (r : ℕ) (L : GramLattice (Fin r)), ∀ T : GramLattice (Fin 3),
      L.Represents T ↔ ¬ ∃ M ∈ D, T.Isometric M := by
  obtain ⟨m, K, hK, huniv⟩ := exists_universal_compl t ht F
  refine ⟨n + m, orthogonalSumFin W K, fun T => ⟨fun hrep ⟨M, hM, hiso⟩ => hexcl M hM m K hK
    (((isometric_orthogonalSumFin W K).represents.trans hrep).trans hiso.represents), fun hT => ?_⟩⟩
  rcases hcover T with h | ⟨m', K', hm', hK', hrep⟩
  · exact absurd h hT
  · exact (isometric_orthogonalSumFin W K).symm.represents.trans
      ((Represents.orthogonalSum_right W (huniv m' K' hm' hK')).trans hrep)

/-- A cover with complements of minimum at least `t` is one with complements `ComplP t False`. -/
theorem cover_complP {n : ℕ} {W : GramLattice (Fin n)} {t : ℤ} {D : List (GramLattice (Fin 3))}
    (h : ∀ T : GramLattice (Fin 3), (∃ M ∈ D, T.Isometric M) ∨
      ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ MinimumGe t K ∧ (W.orthogonalSum K).Represents T)
    (T : GramLattice (Fin 3)) : (∃ M ∈ D, T.Isometric M) ∨
      ∃ (m : ℕ) (K : GramLattice (Fin m)), m ≤ 3 ∧ ComplP t False K ∧
        (W.orthogonalSum K).Represents T := by
  rcases h T with h | ⟨m, K, hm, hK, hrep⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, K, hm, ⟨hK, fun hF => hF.elim⟩, hrep⟩

/-- **For each row of Table 1 there is a lattice whose exceptions are exactly the row**: it
represents a ternary lattice if and only if that lattice is isometric to no member of the row. -/
theorem exists_testRow3_host (i : Fin 6) : ∃ (r : ℕ) (L : GramLattice (Fin r)),
    ∀ T : GramLattice (Fin 3), L.Represents T ↔ ¬ ∃ M ∈ testRowList3 i, T.Isometric M := by
  fin_cases i
  · refine testRow3_host_of (standardLattice 2) 2 le_rfl False testRow3_1 (fun T => ?_)
      (fun M hM m H hH => ?_)
    · rcases cover1 T with h | ⟨m, H, hm, hH, hrep⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, H, hm, ⟨hH.minimumGe, fun hF => hF.elim⟩, hrep⟩
    · simp only [testRow3_1, List.mem_cons, List.not_mem_nil, or_false] at hM
      subst hM
      exact exclusion1 H (hH.1.noUnit le_rfl)
  · refine testRow3_host_of (standardLattice 3) 2 le_rfl True testRow3_2 (fun T => ?_)
      (fun M hM m H hH => ?_)
    · rcases cover2 T with h | ⟨m, H, hm, hH, hrep⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, H, hm, ⟨hH.1.minimumGe, fun _ => hH.2⟩, hrep⟩
    · simp only [testRow3_2, List.mem_cons, List.not_mem_nil, or_false] at hM
      subst hM
      exact exclusion2 H ⟨hH.1.noUnit le_rfl, hH.2 trivial⟩
  · exact testRow3_host_of host3 4 (by norm_num) False testRow3_3 (cover_complP cover3)
      fun M hM m K hK => exclusion3 M hM m K hK.1
  · exact testRow3_host_of host4 4 (by norm_num) False testRow3_4 (cover_complP cover4)
      fun M hM m K hK => exclusion4 M hM m K hK.1
  · exact testRow3_host_of host5 3 (by norm_num) False testRow3_5 (cover_complP cover5)
      fun M hM m K hK => exclusion5 M hM m K hK.1
  · exact testRow3_host_of host6 4 (by norm_num) False testRow3_6 (cover_complP cover6)
      fun M hM m K hK => exclusion6 M hM m K hK.1

end UniversalityCriteria

end KimKimOh
