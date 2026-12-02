import KimKimOh.Genus.LocalGeneric
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Local representations of ternaries at odd primes

For a host `K` (a symmetric integer matrix) and an odd prime `p`:

* `rank3_of_criteria`: if `K` represents over `ℤ_p` every ternary of rank at least 2 modulo
  `p` and every ternary with a diagonal entry prime to `p`, then it represents every ternary of
  nonzero determinant. Induction on the `p`-adic valuation of the determinant: a ternary `T ≡ 0`
  (mod `p`) is `p² T₂`, or lies in an integral superlattice `T'` of index `p`, built on an
  isotropic vector of `T / p` modulo `p` (`exists_isotropic`).
* `locallyRepresents_conj`: a change of basis of determinant prime to `p`.
* `rank3_of_host6`: the two criteria hold at every odd prime dividing none of the invariants of
  a sublattice `hostForm6 α s q r β = hostForm α s q r ⊥ ⟨β⟩` of `K`: the rank criterion from
  `hostForm` (`rank_of_host`), and every line class from `⟨α (sr - q²)⟩ ⊥ ⟨β⟩`
  (`seed_hostForm6_of_diagonal`).
* `isSquare_or_isSquare`, `exists_sq_class`: square classes modulo `p` (for `OddNormalForm`).
* `locallyRepresents_rank_le_3`: from the ternaries to every lattice of rank at most 3 (at
  every prime).
-/

open Matrix

namespace KimKimOh.LocalRank3

open Local Local.OddPrime LocalGeneric

/-! ### Changes of basis prime to `p` -/

/-- **A change of basis of determinant prime to `p`.** If `Pᵀ T P = T'` and `p ∤ det P`, then
`T'` represents `T` over `ℤ_p`: `R = u adj(P)` with `u det P ≡ 1 (mod pᵏ)` has `P R ≡ 1`. -/
theorem locallyRepresents_conj {n : ℕ} {T T' : Matrix (Fin n) (Fin n) ℤ} {p : ℕ} (hp : p.Prime)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : Pᵀ * T * P = T') (hd : ¬ (p : ℤ) ∣ P.det) :
    LocallyRepresents T' T p := by
  intro k
  have hcop : IsCoprime P.det ((p : ℤ) ^ k) :=
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hd).symm.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u • P.adjugate, fun i j => ?_⟩
  have hPR : P * (u • P.adjugate) = (1 - v * (p : ℤ) ^ k) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    congr 1
    linarith
  have key : (u • P.adjugate)ᵀ * T' * (u • P.adjugate) = (1 - v * (p : ℤ) ^ k) ^ 2 • T := by
    rw [← hP]
    calc (u • P.adjugate)ᵀ * (Pᵀ * T * P) * (u • P.adjugate)
        = (P * (u • P.adjugate))ᵀ * T * (P * (u • P.adjugate)) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (1 - v * (p : ℤ) ^ k) ^ 2 • T := by
          rw [hPR, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
            Matrix.mul_one, smul_smul, sq]
  rw [key, Matrix.smul_apply, smul_eq_mul]
  exact ⟨(v ^ 2 * (p : ℤ) ^ k - 2 * v) * T i j, by ring⟩

/-! ### Isotropic vectors modulo `p` -/

theorem quad_rank3 (g : Form3) (v : Fin 3 → ℤ) : v ⬝ᵥ (g.toMatrix *ᵥ v) =
    g.a * v 0 ^ 2 + 2 * g.b * v 0 * v 1 + g.c * v 1 ^ 2 + 2 * g.d * v 0 * v 2 +
      2 * g.e * v 1 * v 2 +
      g.f * v 2 ^ 2 := by
  simp [Form3.toMatrix, dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- **An isotropic vector modulo `p`** with a coordinate prime to `p`, for every ternary, `p` odd:
`e₀` if `p ∣ a`; `(b, -a, 0)` if `p ∣ ac - b²`; otherwise `(x, y, 1)` from
`a δ Q(v) = δ (ax + by + dz)² + (δ y + (ae - bd) z)² + a det z²`, `δ = ac - b²`, and a solution of
`δ X² + Y² = -a det` (`exists_sq_add`). -/
theorem exists_isotropic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (g : Form3) :
    ∃ (v : Fin 3 → ℤ) (k : Fin 3), ¬ (p : ℤ) ∣ v k ∧ (p : ℤ) ∣ v ⬝ᵥ (g.toMatrix *ᵥ v) := by
  have hp1 : ¬ (p : ℤ) ∣ 1 :=
      fun h => hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  by_cases ha : (p : ℤ) ∣ g.a
  · exact ⟨![1, 0, 0], 0, by simpa using hp1, by rw [quad_rank3]; simpa using ha⟩
  by_cases hδ : (p : ℤ) ∣ g.a * g.c - g.b * g.b
  · refine ⟨![g.b, -g.a, 0], 1, by simpa using ha, ?_⟩
    rw [quad_rank3]
    obtain ⟨m, hm⟩ := hδ
    exact ⟨g.a * m, by simp; linear_combination g.a * hm⟩
  · have hA : (g.a : ZMod p) ≠ 0 := intCast_ne_zero_of_not_dvd ha
    have hΔ : ((g.a * g.c - g.b * g.b : ℤ) : ZMod p) ≠ 0 := intCast_ne_zero_of_not_dvd hδ
    obtain ⟨X, Y, hXY⟩ :=
        exists_sq_add (card_zmod_odd hp2) hΔ one_ne_zero (-((g.a : ZMod p) * g.det))
    set Δ : ZMod p := ((g.a * g.c - g.b * g.b : ℤ) : ZMod p) with hΔdef
    set y : ZMod p := (Y - ((g.a : ZMod p) * g.e - g.b * g.d)) / Δ with hy
    set x : ZMod p := (X - g.b * y - g.d) / g.a with hx
    refine ⟨![(x.val : ℤ), (y.val : ℤ), 1], 2, by simpa using hp1, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, quad_rank3]
    have hy' : Δ * y = Y - ((g.a : ZMod p) * g.e - g.b * g.d) := by rw [hy]; field_simp
    have hx' : (g.a : ZMod p) * x = X - g.b * y - g.d := by rw [hx]; field_simp
    have hdet : (g.det : ZMod p) = Δ * g.f - g.c * g.d * g.d + 2 * g.b * g.d * g.e -
        g.a * g.e * g.e := by
      rw [hΔdef]; simp [Form3.det, Form3.delta]
    have hxv : (((x.val : ℕ) : ℤ) : ZMod p) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hyv : (((y.val : ℕ) : ℤ) : ZMod p) = y := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_one, hxv, hyv]
    have key : (g.a : ZMod p) * Δ * ((g.a : ZMod p) * x ^ 2 + 2 * g.b * x * y + g.c * y ^ 2 +
        2 * g.d * x * 1 +
        2 * g.e * y * 1 + g.f * 1 ^ 2) = 0 := by
      rw [hΔdef] at hy' hXY hdet ⊢
      push_cast at hy' hXY hdet ⊢
      rw [hdet] at hXY
      linear_combination (X + g.a * x + g.b * y + g.d) * ((g.a * g.c - g.b * g.b) * hx') +
        (Y + (g.a * g.c - g.b * g.b) * y + (g.a * g.e - g.b * g.d)) * hy' + hXY
    exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero hA hΔ)

/-! ### The induction on the valuation of the determinant -/

/-- A basis of determinant prime to `p` with a given first column `v`, when `p ∤ v k`. -/
theorem exists_basis {p : ℕ} (v : Fin 3 → ℤ) (k : Fin 3) (hk : ¬ (p : ℤ) ∣ v k) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, (∀ i, P i 0 = v i) ∧ ¬ (p : ℤ) ∣ P.det := by
  fin_cases k
  · exact ⟨!![v 0, 0, 0; v 1, 1, 0; v 2, 0, 1], fun i => by fin_cases i <;> rfl,
      by simpa [Matrix.det_fin_three] using hk⟩
  · exact ⟨!![v 0, 1, 0; v 1, 0, 0; v 2, 0, 1], fun i => by fin_cases i <;> rfl,
      by simpa [Matrix.det_fin_three] using hk⟩
  · exact ⟨!![v 0, 1, 0; v 1, 0, 1; v 2, 0, 0], fun i => by fin_cases i <;> rfl,
      by simpa [Matrix.det_fin_three] using hk⟩

theorem conj_zero_zero (P M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) (hP : ∀ i, P i 0 = v i) :
    (Pᵀ * M * P) 0 0 = v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, hP, Finset.sum_mul,
      Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem prime_dvd_of_sq {p : ℕ} (hp : p.Prime) {x y z : ℤ} (hx : (p : ℤ) ∣ x)
    (h : (p : ℤ) ∣ x * y - z * z) : (p : ℤ) ∣ z := by
  have : (p : ℤ) ∣ z * z := by
    have := dvd_sub (dvd_mul_of_dvd_left hx y) h
    simpa using this
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2) (by simpa [sq] using this)

/-- **Ternaries at an odd prime from two criteria.** If `K` represents over `ℤ_p` every ternary of
rank at least 2 modulo `p` and every ternary with a diagonal entry prime to `p`, it represents
every ternary of nonzero determinant. -/
theorem rank3_of_criteria {ι : Type*} [Fintype ι] {K : Matrix ι ι ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hrank : ∀ g : Form3, ¬ g.RankLeOneMod p → LocallyRepresents K g.toMatrix p)
    (hline : ∀ g : Form3, (¬ (p : ℤ) ∣ g.a ∨ ¬ (p : ℤ) ∣ g.c ∨ ¬ (p : ℤ) ∣ g.f) →
      LocallyRepresents K g.toMatrix p) :
    ∀ g : Form3, g.det ≠ 0 → LocallyRepresents K g.toMatrix p := by
  have hpZ := Nat.prime_iff_prime_int.mp hp.out
  suffices H : ∀ N : ℕ, ∀ g : Form3, ¬ (p : ℤ) ^ N ∣ g.det → LocallyRepresents K g.toMatrix p by
    intro g hg
    refine H g.det.natAbs g fun h => ?_
    have h1 := Int.natAbs_le_of_dvd_ne_zero h hg
    have h2 : g.det.natAbs < p ^ g.det.natAbs := Nat.lt_pow_self hp.out.one_lt
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    omega
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN
  by_cases hr : g.RankLeOneMod p
  swap
  · exact hrank g hr
  by_cases hdiag : ¬ (p : ℤ) ∣ g.a ∨ ¬ (p : ℤ) ∣ g.c ∨ ¬ (p : ℤ) ∣ g.f
  · exact hline g hdiag
  push Not at hdiag
  obtain ⟨ha, hc, hf⟩ := hdiag
  have hmin := hr
  simp only [Form3.RankLeOneMod, Form3.minors, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hmin
  have hb := prime_dvd_of_sq hp.out ha hmin.1
  have hd := prime_dvd_of_sq hp.out ha hmin.2.1
  have he := prime_dvd_of_sq hp.out hc hmin.2.2.1
  obtain ⟨a₁, ha₁⟩ := ha
  obtain ⟨b₁, hb₁⟩ := hb
  obtain ⟨c₁, hc₁⟩ := hc
  obtain ⟨d₁, hd₁⟩ := hd
  obtain ⟨e₁, he₁⟩ := he
  obtain ⟨f₁, hf₁⟩ := hf
  set g₁ : Form3 := ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩
  have hg : g.toMatrix = (p : ℤ) • g₁.toMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Form3.toMatrix, g₁, ha₁, hb₁, hc₁, hd₁, he₁, hf₁]
  obtain ⟨v, k, hk, hv⟩ := exists_isotropic hp2 g₁
  obtain ⟨P, hP0, hPdet⟩ := exists_basis v k hk
  set S := Pᵀ * g₁.toMatrix * P with hS
  have hS00 : (p : ℤ) ∣ S 0 0 := by rw [hS, conj_zero_zero P _ v hP0]; exact hv
  obtain ⟨m, hm⟩ := hS00
  have hSs : Sᵀ = S := by
    rw [hS, transpose_mul, transpose_mul, transpose_transpose, Form3.toMatrix_transpose,
        Matrix.mul_assoc]
  have hs (i j : Fin 3) : S j i = S i j := by simpa using congrFun (congrFun hSs i) j
  have hs10 := hs 0 1
  have hs20 := hs 0 2
  have hs21 := hs 1 2
  set g' : Form3 := ⟨m, S 0 1, p * S 1 1, S 0 2, p * S 1 2, p * S 2 2⟩
  set D : Matrix (Fin 3) (Fin 3) ℤ := !![(p : ℤ), 0, 0; 0, 1, 0; 0, 0, 1]
  have hD : Dᵀ * g'.toMatrix * D = Pᵀ * g.toMatrix * P := by
    rw [hg, Matrix.mul_smul, Matrix.smul_mul, ← hS]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, g', Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three, hm, hs10, hs20,
          hs21] <;> ring
  have hdet : (p : ℤ) ^ 2 * g'.det = P.det ^ 2 * g.det := by
    have := congrArg Matrix.det hD
    rw [det_mul, det_mul, det_mul, det_mul, det_transpose, det_transpose, Form3.det_toMatrix,
      Form3.det_toMatrix] at this
    have hDd : D.det = p := by simp [D, Matrix.det_fin_three]
    rw [hDd] at this
    linear_combination this
  have hN2 : 2 ≤ N := by
    by_contra hlt
    apply hN
    have : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * g'.det := dvd_mul_right _ _
    rw [hdet] at this
    have hdvd : (p : ℤ) ^ 2 ∣ g.det := by
      have hc : IsCoprime ((p : ℤ) ^ 2) (P.det ^ 2) :=
        ((hpZ.coprime_iff_not_dvd).mpr hPdet).pow
      exact hc.dvd_of_dvd_mul_left this
    exact (pow_dvd_pow _ (by omega)).trans hdvd
  have h' : ¬ (p : ℤ) ^ (N - 2) ∣ g'.det := by
    rintro ⟨t, ht⟩
    apply hN
    have h1 : (p : ℤ) ^ N ∣ P.det ^ 2 * g.det :=
      ⟨t, by rw [← hdet, ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN2]⟩
    have hc : IsCoprime ((p : ℤ) ^ N) (P.det ^ 2) := ((hpZ.coprime_iff_not_dvd).mpr hPdet).pow
    exact hc.dvd_of_dvd_mul_left h1
  have IH := ih (N - 2) (by omega) g' h'
  exact (IH.trans (locallyRepresents_of_eq D hD p)).trans
      (locallyRepresents_conj hp.out P rfl hPdet)

/-! ### The criteria from hosts -/

section Hosts

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℤ}

/-- **The rank criterion** at an odd prime dividing none of the invariants of
`hostForm α s q r ⊆ K`. -/
theorem rank_of_host {e : Matrix ι (Fin 5) ℤ} {α s q r : ℤ} (he : eᵀ * K * e = hostForm α s q r)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hnd : ∀ n ∈ [2, α, s, s * r - q ^ 2], ¬ (p : ℤ) ∣ n)
    (g : Form3) (hg : ¬ g.RankLeOneMod p) : LocallyRepresents K g.toMatrix p := by
  have := Fact.mk hp
  have h n (hn : n ∈ [2, α, s, s * r - q ^ 2]) : (n : ZMod p) ≠ 0 :=
      intCast_ne_zero_of_not_dvd (hnd n hn)
  exact .of_host e he <| locallyRepresents_hostForm hp hp2 <| seed_hostForm_of_rank
    (card_zmod_odd hp2) (by exact_mod_cast h 2 (by simp)) (h α (by simp)) (h s (by simp))
    (by exact_mod_cast h _ (by simp)) (rankGe2_of_rankGe2Mod hg)

/-- A unit `x` with `x j` a square modulo `p` is `j u²` modulo `p` for a unit `u`. -/
theorem exists_sq_class {p : ℕ} [Fact p.Prime] {x j : ℤ} (hx : ¬ (p : ℤ) ∣ x) (hj : ¬ (p : ℤ) ∣ j)
    (hsq : IsSquare ((x * j : ℤ) : ZMod p)) : ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ x - j * u ^ 2 := by
  obtain ⟨t, ht⟩ := hsq
  have hj' := intCast_ne_zero_of_not_dvd hj
  have hx' := intCast_ne_zero_of_not_dvd hx
  set w : ZMod p := t / j
  have hw : (x : ZMod p) = j * w ^ 2 := by
    push_cast at ht
    have : (x : ZMod p) * j = t * t := ht
    simp only [w]; field_simp; linear_combination this
  have hw0 : w ≠ 0 := fun h0 => hx' (by rw [hw, h0]; ring)
  have hwv : (((w.val : ℕ) : ℤ) : ZMod p) = w := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨w.val, fun h => hw0 ?_, ?_⟩
  · rw [← hwv]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hw]; ring

/-- If `j₁ j₂` is not a square modulo `p`, every unit `x` has `x j₁` or `x j₂` a square. -/
theorem isSquare_or_isSquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x j₁ j₂ : ℤ} (hx : ¬ (p : ℤ) ∣ x)
    (hj₁ : ¬ (p : ℤ) ∣ j₁) (hns : ¬ IsSquare ((j₁ * j₂ : ℤ) : ZMod p)) :
    IsSquare ((x * j₁ : ℤ) : ZMod p) ∨ IsSquare ((x * j₂ : ℤ) : ZMod p) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hx' := intCast_ne_zero_of_not_dvd hx
  have hj₁' := intCast_ne_zero_of_not_dvd hj₁
  have e1 := quadraticChar_neg_one_iff_not_isSquare.mpr h1
  have e2 := quadraticChar_neg_one_iff_not_isSquare.mpr hns
  have hprod : IsSquare (((x * j₁ : ℤ) : ZMod p) * ((j₁ * j₂ : ℤ) : ZMod p)) := by
    have hne : ((x * j₁ : ℤ) : ZMod p) * ((j₁ * j₂ : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact h1 (h0 ▸ ⟨0, by ring⟩)
      · exact hns (h0 ▸ ⟨0, by ring⟩)
    refine (quadraticChar_one_iff_isSquare hne).mp ?_
    rw [map_mul, e1, e2]; norm_num
  apply h2
  obtain ⟨t, ht⟩ := hprod
  refine ⟨t / j₁, ?_⟩
  push_cast at ht ⊢
  field_simp
  linear_combination ht

end Hosts

/-! ### A senary host: every line class -/

section Host6

variable {R S : Type*} [Zero R] [One R] [Zero S] [One S]

/-- `hostForm α a q r ⊥ ⟨β⟩`. -/
def hostForm6 (α a q r β : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, α, 0, 0, 0; 0, 0, 0, a, q, 0; 0, 0, 0, q, r, 0;
     0, 0, 0, 0, 0, β]

theorem hostForm6_transpose (α a q r β : R) : (hostForm6 α a q r β)ᵀ = hostForm6 α a q r β := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem map_hostForm6 (φ : R → S) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (α a q r β : R) :
    (hostForm6 α a q r β).map φ = hostForm6 (φ α) (φ a) (φ q) (φ r) (φ β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hostForm6, h0, h1]

end Host6

section FiniteField6

variable {F : Type*} [Field F]

/-- `H ⊥ H ⊥ ⟨δ⟩ ⊥ ⟨β⟩`. -/
def splitForm6 (δ β : F) : Matrix (Fin 6) (Fin 6) F :=
  !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, δ, 0;
     0, 0, 0, 0, 0, β]

/-- `splitBasis` extended by the last basis vector. -/
def splitBasis6 (α p q r a b μ ν : F) : Matrix (Fin 6) (Fin 6) F :=
  !![a, -a / (2 * α), b, -b / (2 * α), 0, 0;
     b, -b / (2 * α), -a, a / (2 * α), 0, 0;
     1, 1 / (2 * α), 0, 0, 0, 0;
     0, 0, μ, μ / (2 * α), -(q * μ + r * ν), 0;
     0, 0, ν, ν / (2 * α), p * μ + q * ν, 0;
     0, 0, 0, 0, 0, 1]

theorem splitBasis6_spec (h2 : (2 : F) ≠ 0) {α p q r a b μ ν : F} (β : F) (hα : α ≠ 0)
    (hab : a ^ 2 + b ^ 2 = -α) (hμ : p * μ ^ 2 + 2 * q * μ * ν + r * ν ^ 2 = α) :
    (splitBasis6 α p q r a b μ ν)ᵀ * hostForm6 α p q r β * splitBasis6 α p q r a b μ ν =
      splitForm6 (α * (p * r - q ^ 2)) β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitBasis6, hostForm6, splitForm6, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;>
    first
    | ring1
    | linear_combination hab
    | linear_combination -hab
    | linear_combination hab + hμ
    | linear_combination -hab + hμ
    | linear_combination (p * r - q ^ 2) * hμ

/-- `splitForm t ⊆ splitForm6 δ β` when `δ x² + β y² = t`. -/
theorem line6_spec {δ β t x y : F} (h : δ * x ^ 2 + β * y ^ 2 = t) :
    (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, x; 0, 0, 0, 0, y] :
      Matrix (Fin 6) (Fin 5) F)ᵀ * splitForm6 δ β *
      !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, x; 0, 0, 0, 0, y] =
      splitForm t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitForm6, splitForm, Matrix.mul_apply, Fin.sum_univ_succ]
  linear_combination h

/-- **Every line class in a senary host.** Over a finite field of odd order, a nondegenerate
`hostForm6 α p q r β` has a seed for every ternary with a nonzero diagonal entry. -/
theorem seed_hostForm6_of_diagonal [Fintype F] (hF : Fintype.card F % 2 = 1) (h2 : (2 : F) ≠ 0)
    {α p q r β : F} (hα : α ≠ 0) (hp : p ≠ 0) (hd : p * r - q ^ 2 ≠ 0) (hβ : β ≠ 0)
    {a b c d e f : F}
    (h : a ≠ 0 ∨ c ≠ 0 ∨ f ≠ 0) : Seed (hostForm6 α p q r β) (rank3Matrix a b c d e f) := by
  obtain ⟨a', b', hab⟩ := exists_sq_add hF one_ne_zero one_ne_zero (-α)
  obtain ⟨μ, ν, hμ⟩ := exists_rank2 hF hp hd α
  have hδ : α * (p * r - q ^ 2) ≠ 0 := mul_ne_zero hα hd
  refine Seed.of_host _ (splitBasis6_spec (a := a') (b := b') h2 β hα
      (by linear_combination hab) hμ) ?_
  have key : ∀ a b c d e f : F, a ≠ 0 → Seed (splitForm6 (α * (p * r - q ^ 2)) β)
      (rank3Matrix a b c d e f) := by
    intro a b c d e f ha
    obtain ⟨x, y, hxy⟩ := exists_sq_add hF hδ hβ a
    refine Seed.of_host _ (line6_spec hxy) (Seed.of_isometric (isometric_split ha b c d e f) ?_)
    simpa using seed_splitForm_line h2 ha one_ne_zero (c - b * b / a) (e - b * d / a)
        (f - d * d / a)
  rcases h with h | h | h
  · exact key a b c d e f h
  · exact Seed.of_isometric (isometric_swap01 a b c d e f) (key c b a e d f h)
  · exact Seed.of_isometric (isometric_swap02 a b c d e f) (key f e c d b a h)

end FiniteField6

/-- **The line criterion from a senary host** `hostForm6 α s q r β ⊆ K` at an odd prime dividing
none of its invariants: every ternary with a diagonal entry prime to `p`. -/
theorem line_of_host6 {ι : Type*} [Fintype ι] {K : Matrix ι ι ℤ} {e : Matrix ι (Fin 6) ℤ}
    {α s q r β : ℤ}
    (he : eᵀ * K * e = hostForm6 α s q r β) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnd : ∀ n ∈ [2, α, s, s * r - q ^ 2, β], ¬ (p : ℤ) ∣ n) (g : Form3)
    (hg : ¬ (p : ℤ) ∣ g.a ∨ ¬ (p : ℤ) ∣ g.c ∨ ¬ (p : ℤ) ∣ g.f) :
        LocallyRepresents K g.toMatrix p := by
  have := Fact.mk hp
  have h n (hn : n ∈ [2, α, s, s * r - q ^ 2, β]) : (n : ZMod p) ≠ 0 :=
      intCast_ne_zero_of_not_dvd (hnd n hn)
  refine .of_host e he (locallyRepresents_of_seed hp2 (hostForm6_transpose _ _ _ _ _)
      g.toMatrix_transpose ?_)
  rw [map_hostForm6 _ (map_zero _) (map_one _), Form3.toMatrix_eq_matrix3, map_rank3Matrix]
  simp only [eq_intCast]
  refine seed_hostForm6_of_diagonal (card_zmod_odd hp2) (by exact_mod_cast h 2 (by simp))
    (h α (by simp))
    (h s (by simp)) (by exact_mod_cast h _ (by simp)) (h β (by simp)) ?_
  rcases hg with h | h | h
  exacts [Or.inl (intCast_ne_zero_of_not_dvd h), Or.inr (Or.inl (intCast_ne_zero_of_not_dvd h)),
    Or.inr (Or.inr (intCast_ne_zero_of_not_dvd h))]

/-- The inclusion of the first five coordinates. -/
def J65 : Matrix (Fin 6) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]

/-- The first five coordinates of `hostForm6`. -/
theorem hostForm6_restrict (α s q r β : ℤ) : J65ᵀ * hostForm6 α s q r β * J65 =
    hostForm α s q r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J65, hostForm6, hostForm, Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- **Ternaries at an odd prime from a senary host** `hostForm6 α s q r β ⊆ K` dividing none of
whose invariants is `p`. -/
theorem rank3_of_host6 {ι : Type*} [Fintype ι] {K : Matrix ι ι ℤ} {e : Matrix ι (Fin 6) ℤ}
    {α s q r β : ℤ} (he : eᵀ * K * e = hostForm6 α s q r β) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnd : ∀ n ∈ [2, α, s, s * r - q ^ 2, β], ¬ (p : ℤ) ∣ n) (g : Form3) (hg : g.det ≠ 0) :
    LocallyRepresents K g.toMatrix p := by
  have := Fact.mk hp
  have he5 : (e * J65)ᵀ * K * (e * J65) = hostForm α s q r := by
    rw [transpose_mul, show J65ᵀ * eᵀ * K * (e * J65) = J65ᵀ * (eᵀ * K * e) * J65 by
      simp only [Matrix.mul_assoc], he, hostForm6_restrict]
  have hnd5 : ∀ n ∈ [2, α, s, s * r - q ^ 2], ¬ (p : ℤ) ∣ n := fun n hn =>
    hnd n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; tauto)
  exact rank3_of_criteria hp2 (rank_of_host he5 hp hp2 hnd5) (line_of_host6 he hp hp2 hnd) g hg

/-! ### From ternaries to every rank at most 3 -/

/-- **Local 3-universality from the ternaries.** A lattice representing every ternary of nonzero
determinant over `ℤ_p` represents every lattice of rank at most 3 over `ℤ_p`. -/
theorem locallyRepresents_rank_le_3 {ι : Type*} [Fintype ι] {K : Matrix ι ι ℤ} {p : ℕ}
    (h : ∀ g : Form3, g.det ≠ 0 → LocallyRepresents K g.toMatrix p) :
    ∀ ⦃m : ℕ⦄, m ≤ 3 → ∀ T : GramLattice (Fin m), LocallyRepresents K T.gram p := by
  intro m hm T
  match m, hm, T with
  | 0, _, T => exact fun _ => ⟨0, fun i => i.elim0⟩
  | 1, _, T =>
    have ht : 0 < T.gram 0 0 := by simpa [Matrix.det_unique] using T.gram_det_pos
    refine (h ⟨T.gram 0 0, 0, 1, 0, 0, 1⟩ (by simp [Form3.det, Form3.delta]; omega)).trans
      (locallyRepresents_of_eq (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℤ) ?_ p)
    ext i j; fin_cases i; fin_cases j; simp [Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 2, _, T =>
    have hs : T.gram 1 0 = T.gram 0 1 := by simpa using congrFun (congrFun T.gram_isSymm.eq 0) 1
    have hd : 0 < T.gram.det := T.gram_det_pos
    rw [det_fin_two, hs] at hd
    refine (h ⟨T.gram 0 0, T.gram 0 1, T.gram 1 1, 0, 0, 1⟩
      (by simp [Form3.det, Form3.delta]; nlinarith)).trans
      (locallyRepresents_of_eq (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℤ) ?_ p)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three, hs]
  | 3, _, T =>
    have h' := Form3.toMatrix_ofMatrix T.gram_isSymm
    rw [← h']
    exact h _ (by rw [← Form3.det_toMatrix, h']; exact T.gram_det_pos.ne')

end KimKimOh.LocalRank3
