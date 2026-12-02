import KimKimOh.Classification.Reduce
import KimKimOh.Reduced
import KimKimOh.OfGram

/-!
# Tools for the minimal criteria for 3-universality

General tools for *Minimal criteria for 3-universality* (`docs/UNIVERSALITY_CRITERIA.md`).

* `MinimumGe t K`: every nonzero vector of `K` has norm at least `t` (`min K ≥ t`). It is preserved
  by orthogonal sums (`MinimumGe.orthogonalSum`).
* `ofGram2 d e f`, `ofGram3 a b c u v w`: the lattices `[d, e, f]` and `Γ(a, b, c; u, v, w)`, from
  the positivity of their leading minors; `ofGram1 m` is `⟨m⟩`.
* `NoUnit H`: `H` has no vector of norm 1.
* `Represents.orthogonalSum_right`: if `H` represents `S`, then `A ⊥ H` represents `A ⊥ S`.
* `exists_common_host`: for a family `W ⊥ K` whose complements `K` are closed under orthogonal
  sums, finitely many lattices each represented by a member are represented by one member (§3).
* `rank2_min_of_det`, `rank2_min_of_box`, `rank2_min_of_dominant`: three ways to bound the minimum
  of a binary form from below (Appendix A).
* `represents_of_parts`: a representation of a ternary lattice by `W ⊥ K` from the two components of
  the images of its basis.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

/-! ### The minimum of a lattice -/

/-- `min K ≥ t`: every nonzero vector of `K` has norm at least `t`. -/
def MinimumGe {ι : Type*} [Fintype ι] (t : ℤ) (K : GramLattice ι) : Prop :=
  ∀ y : ι → ℤ, y ≠ 0 → t ≤ K.quadraticForm y

theorem MinimumGe.mono {ι : Type*} [Fintype ι] {s t : ℤ} {K : GramLattice ι} (h : MinimumGe t K)
    (hst : s ≤ t) : MinimumGe s K :=
  fun y hy => hst.trans (h y hy)

theorem quadraticForm_zero {ι : Type*} [Fintype ι] (K : GramLattice ι) : K.quadraticForm 0 = 0 :=
  (K.quadraticForm_eq_zero_iff).mpr rfl

theorem one_le_sq {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have := pow_ne_zero 2 hx
  have := sq_nonneg x
  omega

/-- A vector of norm below the minimum is zero. -/
theorem MinimumGe.eq_zero {ι : Type*} [Fintype ι] {t : ℤ} {K : GramLattice ι} (h : MinimumGe t K)
    {y : ι → ℤ} (hy : K.quadraticForm y < t) : y = 0 := by
  by_contra h0
  exact absurd (h y h0) (not_le.mpr hy)

/-- The norm of `X y` in `L` is the norm of `y` in the lattice with Gram matrix `Xᵀ G X`. -/
theorem quadraticForm_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] (L : GramLattice ι)
    (M : GramLattice κ)
    {X : Matrix ι κ ℤ} (hX : Xᵀ * L.gram * X = M.gram) (y : κ → ℤ) :
    L.quadraticForm (X *ᵥ y) = M.quadraticForm y := by
  rw [quadraticForm, bilinearForm_mulVec, hX]
  rfl

theorem MinimumGe.orthogonalSum {ι κ : Type*} [Fintype ι] [Fintype κ] {t : ℤ} {K : GramLattice ι}
    {K' : GramLattice κ} (h : MinimumGe t K) (h' : MinimumGe t K') :
    MinimumGe t (K.orthogonalSum K') := by
  intro y hy
  rw [orthogonalSum_quadraticForm]
  by_cases h1 : y ∘ Sum.inl = 0
  · have h2 : y ∘ Sum.inr ≠ 0 := by
      intro h2
      apply hy
      funext i
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i
    have := h' _ h2
    rw [h1, quadraticForm_zero]
    linarith
  · have := h _ h1
    have := K'.quadraticForm_nonneg (y ∘ Sum.inr)
    linarith

/-- The minimum is an invariant of the isometry class. -/
theorem MinimumGe.of_isometric {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {t : ℤ}
    {K : GramLattice ι} {K' : GramLattice κ} (h : MinimumGe t K) (hiso : K.Isometric K') :
    MinimumGe t K' := by
  obtain ⟨X, hX, -⟩ := hiso
  intro y hy
  rw [← quadraticForm_mulVec K K' hX]
  exact h _ fun h0 => hy (K.injective_of_gram K' hX y h0)

/-- A lattice of rank 0 has no nonzero vector. -/
theorem minimumGe_rank_zero (t : ℤ) (K : GramLattice (Fin 0)) : MinimumGe t K :=
  fun _ hy => absurd not_zero_of_fin0 hy

/-! ### Lattices without a vector of norm 1 -/

/-- `H` has no vector of norm 1. -/
def NoUnit {ι : Type*} [Fintype ι] (H : GramLattice ι) : Prop :=
  ∀ y : ι → ℤ, H.quadraticForm y ≠ 1

theorem NoUnit.of_isometric {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {H : GramLattice ι} {H' : GramLattice κ} (h : NoUnit H) (hiso : H.Isometric H') :
    NoUnit H' := by
  obtain ⟨X, hX, -⟩ := hiso
  intro y hy
  rw [← quadraticForm_mulVec H H' hX] at hy
  exact h _ hy

theorem noUnit_rank_zero (H : GramLattice (Fin 0)) : NoUnit H := by
  intro y hy
  rw [show y = 0 from not_zero_of_fin0, quadraticForm_zero] at hy
  exact absurd hy (by norm_num)

/-- A unary lattice `⟨q⟩` with `q ≥ 2` has no vector of norm 1. -/
theorem noUnit_rank_one (N : GramLattice (Fin 1)) (h : 2 ≤ N.gram 0 0) : NoUnit N := by
  intro y hy
  rw [rank_one_quadraticForm] at hy
  by_cases h0 : y 0 = 0
  · rw [h0] at hy
    norm_num at hy
  · have := mul_le_mul_of_nonneg_left (one_le_sq h0) (by linarith : (0 : ℤ) ≤ N.gram 0 0)
    linarith

/-- A lattice of minimum at least 2 has no vector of norm 1. -/
theorem MinimumGe.noUnit {ι : Type*} [Fintype ι] {t : ℤ} {K : GramLattice ι} (h : MinimumGe t K)
    (ht : 2 ≤ t) : NoUnit K := by
  intro y hy
  by_cases h0 : y = 0
  · rw [h0, quadraticForm_zero] at hy
    exact absurd hy (by norm_num)
  · have := h y h0
    omega

/-- A lattice without a vector of norm 1 has minimum at least 2. -/
theorem NoUnit.minimumGe {ι : Type*} [Fintype ι] {K : GramLattice ι} (h : NoUnit K) :
    MinimumGe 2 K := by
  intro y hy
  have := K.quadraticForm_pos hy
  have := h y
  omega

/-! ### Representations and orthogonal sums -/

/-- If `H` represents `S`, then `A ⊥ H` represents `A ⊥ S`. -/
theorem Represents.orthogonalSum_right {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype μ] (A : GramLattice ι) {H : GramLattice κ} {S : GramLattice μ}
    (h : H.Represents S) : (A.orthogonalSum H).Represents (A.orthogonalSum S) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨fromBlocks 1 0 0 X, ?_⟩
  simp [fromBlocks_transpose, fromBlocks_multiply, hX]

/-- If `A` represents `S`, then `A ⊥ H` represents `S ⊥ H`. -/
theorem Represents.orthogonalSum_left {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] {A : GramLattice ι} {S : GramLattice μ} (h : A.Represents S) (H : GramLattice κ) :
    (A.orthogonalSum H).Represents (S.orthogonalSum H) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨fromBlocks X 0 0 1, ?_⟩
  simp [fromBlocks_transpose, fromBlocks_multiply, hX]

/-- A lattice of rank 0 is an orthogonal summand of no consequence: `L ⊥ N ≅ L`. -/
theorem isometric_orthogonalSum_rank_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : GramLattice ι)
    (N : GramLattice (Fin 0)) : (L.orthogonalSum N).Isometric L :=
  (isometric_of_submatrix L (L.orthogonalSum N) (Equiv.sumEmpty ι (Fin 0)) (by
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · rfl
      · exact j.elim0
    · exact i.elim0)).symm

/-- `I_k` represents `I_j` for `j ≤ k`. -/
theorem standard_represents_standard {j k : ℕ} (h : j ≤ k) :
    (standardLattice k).Represents (standardLattice j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (isometric_standard_add j d).symm.represents.trans (represents_orthogonalSum_left _ _)

/-- If `A` represents `S`, then so does `A ⊥ H`. -/
theorem Represents.of_left {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ]
    {A : GramLattice ι} (H : GramLattice κ) {S : GramLattice μ} (h : A.Represents S) :
    (A.orthogonalSum H).Represents S :=
  (represents_orthogonalSum_left A H).trans h

theorem orthogonalSumFin_represents_left {a b : ℕ} (K : GramLattice (Fin a))
    (K' : GramLattice (Fin b)) :
    (orthogonalSumFin K K').Represents K :=
  (isometric_orthogonalSumFin K K').symm.represents.trans (represents_orthogonalSum_left K K')

theorem orthogonalSumFin_represents_right {a b : ℕ} (K : GramLattice (Fin a))
    (K' : GramLattice (Fin b)) :
    (orthogonalSumFin K K').Represents K' :=
  (isometric_orthogonalSumFin K K').symm.represents.trans (represents_orthogonalSum_right K K')

/-- **A common host.** Let the complements allowed in a family `W ⊥ K` be closed under orthogonal
sums. If each lattice of a finite list is represented by a member of the family, then one member
represents them all. -/
theorem exists_common_host {ι : Type*} [Fintype ι] [DecidableEq ι] (W : GramLattice ι)
    (P : ∀ m : ℕ, GramLattice (Fin m) → Prop)
    (hsum : ∀ (m m' : ℕ) (K : GramLattice (Fin m)) (K' : GramLattice (Fin m')),
      P m K → P m' K' → P (m + m') (orthogonalSumFin K K'))
    (h0 : ∃ (m : ℕ) (K : GramLattice (Fin m)), P m K) (Ts : List (GramLattice (Fin 3)))
    (h : ∀ T ∈ Ts, ∃ (m : ℕ) (K : GramLattice (Fin m)), P m K ∧ (W.orthogonalSum K).Represents T) :
    ∃ (m : ℕ) (K : GramLattice (Fin m)), P m K ∧ ∀ T ∈ Ts, (W.orthogonalSum K).Represents T := by
  induction Ts with
  | nil =>
    obtain ⟨m, K, hK⟩ := h0
    exact ⟨m, K, hK, fun T hT => absurd hT List.not_mem_nil⟩
  | cons T Ts ih =>
    obtain ⟨m, K, hK, hT⟩ := h T List.mem_cons_self
    obtain ⟨m', K', hK', hTs⟩ := ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    refine ⟨m + m', orthogonalSumFin K K', hsum m m' K K' hK hK', fun T' hT' => ?_⟩
    rcases List.mem_cons.mp hT' with rfl | hT'
    · exact (Represents.orthogonalSum_right W (orthogonalSumFin_represents_left K K')).trans hT
    · exact (Represents.orthogonalSum_right W
        (orthogonalSumFin_represents_right K K')).trans (hTs T' hT')

/-! ### Minima of lattices given by their entries -/

/-- A lower bound for all nonzero values of a binary form gives `MinimumGe`. -/
theorem minimumGe_ofGram2 {t d e f : ℤ} (hd : 0 < d) (hδ : 0 < d * f - e * e)
    (h : ∀ s h : ℤ, s ≠ 0 ∨ h ≠ 0 → t ≤ d * s ^ 2 + 2 * e * s * h + f * h ^ 2) :
    MinimumGe t (ofGram2 d e f hd hδ) := by
  intro y hy
  rw [ofGram2_quadraticForm]
  refine h _ _ ?_
  by_contra hc
  push Not at hc
  apply hy
  funext i
  fin_cases i
  · exact hc.1
  · exact hc.2

theorem minimumGe_ofGram1 {t m : ℤ} (hm : 0 < m) (htm : t ≤ m) : MinimumGe t (ofGram1 m hm) := by
  intro y hy
  have hy0 : y 0 ≠ 0 := fun h => hy (funext fun i => by fin_cases i; exact h)
  have h1 := mul_le_mul_of_nonneg_left (one_le_sq hy0) hm.le
  rw [quadraticForm, ofGram1_bilinearForm]
  have e0 : m * y 0 * y 0 = m * y 0 ^ 2 := by ring
  rw [e0]
  linarith

/-- The Gram matrix of a ternary lattice, by its six entries. -/
theorem gram_eq_rank3 (T : GramLattice (Fin 3)) :
    T.gram = !![T.gram 0 0, T.gram 0 1, T.gram 0 2; T.gram 0 1, T.gram 1 1, T.gram 1 2;
      T.gram 0 2, T.gram 1 2, T.gram 2 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact T.gram_comm _ _

theorem det_rank3 (a b c u v w : ℤ) :
    (!![a, u, v; u, b, w; v, w, c] : Matrix (Fin 3) (Fin 3) ℤ).det =
      a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u := by
  rw [det_fin_three]
  simp
  ring

/-! ### The minimum of a binary form -/

/-- Outside `[-B, B]` the square is at least `(B + 1)²`. -/
theorem sq_le_sq_of_out {B x : ℤ} (hB : 0 ≤ B) (h : ¬ (-B ≤ x ∧ x ≤ B)) :
    (B + 1) ^ 2 ≤ x ^ 2 := by
  by_cases hx : -B ≤ x
  · have h1 : B + 1 ≤ x := by
      by_contra hc
      exact h ⟨hx, by omega⟩
    have := mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ B + 1) h1
    nlinarith
  · have h1 : B + 1 ≤ -x := by omega
    have := mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ B + 1) h1
    nlinarith

/-- If `d ≥ t > 0` and `d f - e² ≥ t d`, the form `[d, e, f]` takes no value in `[1, t - 1]`:
`d (d s² + 2 e s h + f h²) = (d s + e h)² + (d f - e²) h²`. -/
theorem rank2_min_of_det {t d e f : ℤ} (ht : 0 < t) (hd : t ≤ d) (hδ : t * d ≤ d * f - e * e)
    (s h : ℤ) (hsh : s ≠ 0 ∨ h ≠ 0) : t ≤ d * s ^ 2 + 2 * e * s * h + f * h ^ 2 := by
  have hd0 : 0 < d := lt_of_lt_of_le ht hd
  by_cases hh : h = 0
  · subst hh
    have hs : s ≠ 0 := by tauto
    have h2 := mul_le_mul_of_nonneg_left (one_le_sq hs) hd0.le
    have e0 : d * s ^ 2 + 2 * e * s * 0 + f * 0 ^ 2 = d * s ^ 2 := by ring
    rw [e0]
    linarith
  · have hpos : 0 ≤ d * f - e * e := le_trans (mul_nonneg ht.le hd0.le) hδ
    have h2 := mul_le_mul_of_nonneg_left (one_le_sq hh) hpos
    have key : d * (d * s ^ 2 + 2 * e * s * h + f * h ^ 2) =
        (d * s + e * h) ^ 2 + (d * f - e * e) * h ^ 2 := by ring
    have h3 : d * t ≤ d * (d * s ^ 2 + 2 * e * s * h + f * h ^ 2) := by
      rw [key]
      linarith [sq_nonneg (d * s + e * h)]
    exact le_of_mul_le_mul_left h3 hd0

/-- A positive-definite form `[d, e, f]` takes no value below `t` outside the box
`|s|, |h| ≤ B` when `t d, t f ≤ (d f - e²)(B + 1)²`; inside the box the values are checked. -/
theorem rank2_min_of_box (B : ℕ) {t d e f : ℤ} (hd : 0 < d) (hδ : 0 < d * f - e * e)
    (h1 : t * d ≤ (d * f - e * e) * ((B : ℤ) + 1) ^ 2)
    (h2 : t * f ≤ (d * f - e * e) * ((B : ℤ) + 1) ^ 2)
    (hbox : ∀ s ∈ intRange B, ∀ h ∈ intRange B, s ≠ 0 ∨ h ≠ 0 →
      t ≤ d * s ^ 2 + 2 * e * s * h + f * h ^ 2)
    (s h : ℤ) (hsh : s ≠ 0 ∨ h ≠ 0) : t ≤ d * s ^ 2 + 2 * e * s * h + f * h ^ 2 := by
  have hf : 0 < f := by
    by_contra hf
    push Not at hf
    have := mul_nonneg hd.le (neg_nonneg.mpr hf)
    nlinarith [mul_self_nonneg e]
  have hB : (0 : ℤ) ≤ B := Int.natCast_nonneg B
  by_cases hs : -(B : ℤ) ≤ s ∧ s ≤ B
  · by_cases hh : -(B : ℤ) ≤ h ∧ h ≤ B
    · exact hbox s (mem_intRange.mpr hs) h (mem_intRange.mpr hh) hsh
    · have h3 := mul_le_mul_of_nonneg_left (sq_le_sq_of_out hB hh) hδ.le
      have key : d * (d * s ^ 2 + 2 * e * s * h + f * h ^ 2) =
          (d * s + e * h) ^ 2 + (d * f - e * e) * h ^ 2 := by ring
      have h4 : d * t ≤ d * (d * s ^ 2 + 2 * e * s * h + f * h ^ 2) := by
        rw [key]
        linarith [sq_nonneg (d * s + e * h)]
      exact le_of_mul_le_mul_left h4 hd
  · have h3 := mul_le_mul_of_nonneg_left (sq_le_sq_of_out hB hs) hδ.le
    have key : f * (d * s ^ 2 + 2 * e * s * h + f * h ^ 2) =
        (f * h + e * s) ^ 2 + (d * f - e * e) * s ^ 2 := by ring
    have h4 : f * t ≤ f * (d * s ^ 2 + 2 * e * s * h + f * h ^ 2) := by
      rw [key]
      linarith [sq_nonneg (f * h + e * s)]
    exact le_of_mul_le_mul_left h4 hf

/-- If `d, f ≥ m ≥ t` and `2 m - 2 |e| ≥ t`, the nonzero values of `[d, e, f]` are at least `t`:
for `s h ≠ 0` the value is at least `m (|s| - |h|)² + (2 m - 2 |e|) |s h|`. -/
theorem rank2_min_of_dominant {t m d e f : ℤ} (ht : 0 ≤ t) (htm : t ≤ m) (hmd : m ≤ d)
    (hmf : m ≤ f) (h1 : t ≤ 2 * m - 2 * e) (h2 : t ≤ 2 * m + 2 * e) (s h : ℤ)
    (hsh : s ≠ 0 ∨ h ≠ 0) : t ≤ d * s ^ 2 + 2 * e * s * h + f * h ^ 2 := by
  have a1 : 0 ≤ (d - m) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
  have a2 : 0 ≤ (f - m) * h ^ 2 := mul_nonneg (by linarith) (sq_nonneg h)
  have hm : 0 ≤ m := ht.trans htm
  rcases lt_trichotomy (s * h) 0 with hneg | hzero | hpos
  · have e1 : d * s ^ 2 + 2 * e * s * h + f * h ^ 2 =
        (d - m) * s ^ 2 + (f - m) * h ^ 2 + m * (s + h) ^ 2 + (2 * m - 2 * e) * (-(s * h)) := by
      ring
    have a3 : 0 ≤ m * (s + h) ^ 2 := mul_nonneg hm (sq_nonneg _)
    have a4 : (2 * m - 2 * e) * 1 ≤ (2 * m - 2 * e) * (-(s * h)) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    rw [e1]
    linarith
  · rcases mul_eq_zero.mp hzero with rfl | rfl
    · have hh : h ≠ 0 := by tauto
      have a3 := mul_le_mul_of_nonneg_left (one_le_sq hh) (hm.trans hmf)
      have e0 : d * 0 ^ 2 + 2 * e * 0 * h + f * h ^ 2 = f * h ^ 2 := by ring
      rw [e0]
      linarith
    · have hs : s ≠ 0 := by tauto
      have a3 := mul_le_mul_of_nonneg_left (one_le_sq hs) (hm.trans hmd)
      have e0 : d * s ^ 2 + 2 * e * s * 0 + f * 0 ^ 2 = d * s ^ 2 := by ring
      rw [e0]
      linarith
  · have e1 : d * s ^ 2 + 2 * e * s * h + f * h ^ 2 =
        (d - m) * s ^ 2 + (f - m) * h ^ 2 + m * (s - h) ^ 2 + (2 * m + 2 * e) * (s * h) := by
      ring
    have a3 : 0 ≤ m * (s - h) ^ 2 := mul_nonneg hm (sq_nonneg _)
    have a4 : (2 * m + 2 * e) * 1 ≤ (2 * m + 2 * e) * (s * h) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    rw [e1]
    linarith

/-! ### Representations from vectors -/

/-- A vector of norm `d` gives a representation of `⟨d⟩`. -/
theorem represents_unary {κ : Type*} [Fintype κ] (H : GramLattice κ) {y : κ → ℤ}
    {d : ℤ} (hd : 0 < d)
    (hy : H.bilinearForm y y = d) : H.Represents (ofGram1 d hd) := by
  rw [represents_iff_vectors]
  refine ⟨fun _ => y, fun i j => ?_⟩
  fin_cases i
  fin_cases j
  simpa [ofGram1, diagonalLatticeFin, diagonalLattice] using hy

/-- Two vectors with Gram matrix `[d, e, f]` give a representation. -/
theorem represents_rank2 {κ : Type*} [Fintype κ] (H : GramLattice κ) (S : GramLattice (Fin 2))
    {d e f : ℤ} (hS : S.gram = !![d, e; e, f]) (x y : κ → ℤ) (hxx : H.bilinearForm x x = d)
    (hxy : H.bilinearForm x y = e) (hyy : H.bilinearForm y y = f) : H.Represents S := by
  rw [represents_iff_vectors]
  refine ⟨![x, y], fun i j => ?_⟩
  rw [hS]
  fin_cases i <;> fin_cases j
  · exact hxx
  · exact hxy
  · show H.bilinearForm y x = e
    rw [H.bilinearForm_comm]
    exact hxy
  · exact hyy

/-- Three vectors with Gram matrix `Γ(a, b, c; u, v, w)` give a representation. -/
theorem represents_rank3 {κ : Type*} [Fintype κ] (H : GramLattice κ) (S : GramLattice (Fin 3))
    {a b c u v w : ℤ} (hS : S.gram = !![a, u, v; u, b, w; v, w, c]) (x y z : κ → ℤ)
    (hxx : H.bilinearForm x x = a) (hyy : H.bilinearForm y y = b) (hzz : H.bilinearForm z z = c)
        (hxy : H.bilinearForm x y = u)
    (hxz : H.bilinearForm x z = v) (hyz : H.bilinearForm y z = w) : H.Represents S := by
  rw [represents_iff_vectors]
  refine ⟨![x, y, z], fun i j => ?_⟩
  rw [hS]
  fin_cases i <;> fin_cases j
  · exact hxx
  · exact hxy
  · exact hxz
  · show H.bilinearForm y x = u
    rw [H.bilinearForm_comm]
    exact hxy
  · exact hyy
  · exact hyz
  · show H.bilinearForm z x = v
    rw [H.bilinearForm_comm]
    exact hxz
  · show H.bilinearForm z y = w
    rw [H.bilinearForm_comm]
    exact hyz
  · exact hzz

/-! ### Representations of ternary lattices by `W ⊥ K` -/

/-- A representation of `Γ(a, b, c; u, v, w)` by `W ⊥ K`, from the components `X, Y, Z` in `W` and
`k₁, k₂, k₃` in `K` of the images of the basis. -/
theorem represents_of_parts {ι κ : Type*} [Fintype ι] [Fintype κ] (W : GramLattice ι)
    (K : GramLattice κ)
    (T : GramLattice (Fin 3)) {a b c u v w : ℤ} (hT : T.gram = !![a, u, v; u, b, w; v, w, c])
    (X Y Z : ι → ℤ) (k₁ k₂ k₃ : κ → ℤ) (h11 : W.bilinearForm X X + K.bilinearForm k₁ k₁ = a)
    (h22 : W.bilinearForm Y Y + K.bilinearForm k₂ k₂ = b)
        (h33 : W.bilinearForm Z Z + K.bilinearForm k₃ k₃ = c)
    (h12 : W.bilinearForm X Y + K.bilinearForm k₁ k₂ = u)
        (h13 : W.bilinearForm X Z + K.bilinearForm k₁ k₃ = v)
    (h23 : W.bilinearForm Y Z + K.bilinearForm k₂ k₃ = w) : (W.orthogonalSum K).Represents T := by
  rw [represents_orthogonalSum_iff]
  refine ⟨![X, Y, Z], ![k₁, k₂, k₃], fun i j => ?_⟩
  rw [hT]
  fin_cases i <;> fin_cases j
  · exact h11
  · exact h12
  · exact h13
  · show W.bilinearForm Y X + K.bilinearForm k₂ k₁ = u
    rw [W.bilinearForm_comm, K.bilinearForm_comm]
    exact h12
  · exact h22
  · exact h23
  · show W.bilinearForm Z X + K.bilinearForm k₃ k₁ = v
    rw [W.bilinearForm_comm, K.bilinearForm_comm]
    exact h13
  · show W.bilinearForm Z Y + K.bilinearForm k₃ k₂ = w
    rw [W.bilinearForm_comm, K.bilinearForm_comm]
    exact h23
  · exact h33

/-- The components of a representation of `Γ(a, b, c; u, v, w)` by `W ⊥ K`. -/
theorem parts_of_represents {ι κ : Type*} [Fintype ι] [Fintype κ] {W : GramLattice ι}
    {K : GramLattice κ}
    {T : GramLattice (Fin 3)} {a b c u v w : ℤ} (hT : T.gram = !![a, u, v; u, b, w; v, w, c])
    (h : (W.orthogonalSum K).Represents T) :
    ∃ (X Y Z : ι → ℤ) (k₁ k₂ k₃ : κ → ℤ), W.bilinearForm X X + K.bilinearForm k₁ k₁ = a ∧
      W.bilinearForm Y Y + K.bilinearForm k₂ k₂ = b ∧ W.bilinearForm Z Z + K.bilinearForm k₃ k₃ =
      c ∧ W.bilinearForm X Y + K.bilinearForm k₁ k₂ = u ∧
      W.bilinearForm X Z + K.bilinearForm k₁ k₃ = v ∧
          W.bilinearForm Y Z + K.bilinearForm k₂ k₃ = w := by
  rw [represents_orthogonalSum_iff] at h
  obtain ⟨x, k, hxk⟩ := h
  rw [hT] at hxk
  exact ⟨x 0, x 1, x 2, k 0, k 1, k 2, hxk 0 0, hxk 1 1, hxk 2 2, hxk 0 1, hxk 0 2, hxk 1 2⟩

end UniversalityCriteria

end KimKimOh
