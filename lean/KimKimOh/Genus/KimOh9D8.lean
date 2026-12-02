import KimKimOh.Genus.KimOh9Data

/-!
# Sublattices of `E₈` with a radical vector modulo 2 lie in a copy of `D₈`

Let `y₀, …, y₅ ∈ E₈` with `B(y₀, yⱼ)` even for all `j`. Then there is a singular class `w` of
`E₈ / 2E₈` (`Q(w) ≡ 0 (mod 4)`, `w ∉ 2E₈`) with `B(w, yⱼ)` even for all `j` (`exists_singular`),
so the `yⱼ` lie in `{x : B(w, x) even} ≅ D₈ ⊂ I₈`, and the lattice they span is represented by `I₈`
(`exists_represents_I8`). This replaces the `2`-adic step in the proof of Kim–Oh, Proposition 3.1.

The existence of `w` is elementary counting over `𝔽₂`, with `q(x) = Q(x)/2 mod 2` and its polar
form `b`: the annihilator `U` of the `ȳⱼ` has at least `2⁸⁻⁶ = 4` elements and contains `ȳ₀`; if
`ȳ₀ = 0`, it has at least `2⁸⁻⁵ = 8` elements, and among `u, v, w, u+v, u+w, v+w, u+v+w` one is
singular; if `q(ȳ₀) = 1`, then for `u ∈ U ∖ {0, ȳ₀}` one of `u`, `u + ȳ₀` is singular.
-/

open Matrix

namespace KimKimOh.KimOh9

/-- The Cartan matrix of `E₈`, in the basis of QuadFormsKB's `e8Data`. -/
def G : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]

/-! ### The quadratic space `E₈ / 2E₈` -/

/-- Half the norm, modulo 2. -/
def qF (u : Fin 8 → ZMod 2) : ZMod 2 :=
  u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 +
    (u 0 * u 2 + u 1 * u 3 + u 2 * u 3 + u 3 * u 4 + u 4 * u 5 + u 5 * u 6 + u 6 * u 7)

/-- The polar form of `qF`, the norm form modulo 2. -/
def bF (u v : Fin 8 → ZMod 2) : ZMod 2 :=
  u 0 * v 2 + u 2 * v 0 + u 1 * v 3 + u 3 * v 1 + u 2 * v 3 + u 3 * v 2 + u 3 * v 4 + u 4 * v 3 +
    u 4 * v 5 + u 5 * v 4 + u 5 * v 6 + u 6 * v 5 + u 6 * v 7 + u 7 * v 6

theorem two_zmod : (2 : ZMod 2) = 0 := rfl

theorem qF_add (u v : Fin 8 → ZMod 2) : qF (u + v) = qF u + qF v + bF u v := by
  simp only [qF, bF, Pi.add_apply]
  linear_combination (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 +
    u 6 * v 6 + u 7 * v 7) * two_zmod

theorem bF_add_left (u u' v : Fin 8 → ZMod 2) : bF (u + u') v = bF u v + bF u' v := by
  simp only [bF, Pi.add_apply]; ring

theorem bF_smul_left (c : ZMod 2) (u v : Fin 8 → ZMod 2) : bF (c • u) v = c * bF u v := by
  simp only [bF, Pi.smul_apply, smul_eq_mul]; ring

theorem G_mulVec (x : Fin 8 → ℤ) : G *ᵥ x = ![2 * x 0 - x 2, 2 * x 1 - x 3, -x 0 + 2 * x 2 - x 3,
    -x 1 - x 2 + 2 * x 3 - x 4, -x 3 + 2 * x 4 - x 5, -x 4 + 2 * x 5 - x 6, -x 5 + 2 * x 6 - x 7,
    -x 6 + 2 * x 7] := by
  ext i; fin_cases i <;> simp [G, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

theorem dot_G (x y : Fin 8 → ℤ) : x ⬝ᵥ (G *ᵥ y) = x 0 * (2 * y 0 - y 2) + x 1 * (2 * y 1 - y 3) +
    x 2 * (-y 0 + 2 * y 2 - y 3) + x 3 * (-y 1 - y 2 + 2 * y 3 - y 4) +
    x 4 * (-y 3 + 2 * y 4 - y 5) +
    x 5 * (-y 4 + 2 * y 5 - y 6) + x 6 * (-y 5 + 2 * y 6 - y 7) + x 7 * (-y 6 + 2 * y 7) := by
  rw [G_mulVec]; simp [dotProduct, Fin.sum_univ_eight]

/-- The cast of the integral bilinear form. -/
theorem bF_cast (x y : Fin 8 → ℤ) :
    bF (fun i => (x i : ZMod 2)) (fun i => (y i : ZMod 2)) = ((x ⬝ᵥ (G *ᵥ y) : ℤ) : ZMod 2) := by
  rw [dot_G]
  simp only [bF]
  push_cast
  linear_combination (-(x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 +
    x 6 * y 6 + x 7 * y 7) + (x 0 * y 2 + x 2 * y 0 + x 1 * y 3 + x 3 * y 1 + x 2 * y 3 +
    x 3 * y 2 + x 3 * y 4 + x 4 * y 3 + x 4 * y 5 + x 5 * y 4 + x 5 * y 6 + x 6 * y 5 +
    x 6 * y 7 + x 7 * y 6) : ZMod 2) * two_zmod

/-- The norm is twice an integer whose parity is `qF`. -/
theorem norm_eq (x : Fin 8 → ℤ) : x ⬝ᵥ (G *ᵥ x) = 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
    x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 - (x 0 * x 2 + x 1 * x 3 + x 2 * x 3 + x 3 * x 4 +
    x 4 * x 5 + x 5 * x 6 + x 6 * x 7)) := by
  rw [dot_G]; ring

/-! ### A singular vector in the annihilator -/

/-- The constraints `u ↦ (b(u, vⱼ))ⱼ`. -/
def bMap {m : ℕ} (v : Fin m → Fin 8 → ZMod 2) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun u j := bF u (v j)
  map_add' u u' := by ext j; exact bF_add_left u u' (v j)
  map_smul' c u := by ext j; exact bF_smul_left c u (v j)

/-- The annihilator of `m` vectors has at least `2⁸⁻ᵐ` elements. -/
theorem card_annihilator {m : ℕ} (v : Fin m → Fin 8 → ZMod 2) :
    2 ^ (8 - m) ≤ (Finset.univ.filter fun u : Fin 8 → ZMod 2 => ∀ j, bF u (v j) = 0).card := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker (bMap v)
  have h2 : Module.finrank (ZMod 2) (LinearMap.range (bMap v)) ≤ m := by
    simpa using Submodule.finrank_le (LinearMap.range (bMap v))
  have h3 : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
  have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (bMap v))
  have hk : Nat.card (LinearMap.ker (bMap v)) =
      (Finset.univ.filter fun u : Fin 8 → ZMod 2 => ∀ j, bF u (v j) = 0).card := by
    show Nat.card {u // u ∈ LinearMap.ker (bMap v)} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext u
    simp [LinearMap.mem_ker, funext_iff, bMap]
  rw [← hk, hc, Nat.card_zmod]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem zmod2_eq_one : ∀ {x : ZMod 2}, x ≠ 0 → x = 1 := by decide

theorem bF_zero (u : Fin 8 → ZMod 2) : bF u 0 = 0 := by simp [bF]

/-- A vector outside a small set, in a set with more elements. -/
theorem exists_mem_not_mem {s : Finset (Fin 8 → ZMod 2)} (t : Finset (Fin 8 → ZMod 2))
    (h : t.card < s.card) : ∃ u ∈ s, u ∉ t :=
  Finset.exists_mem_notMem_of_card_lt_card h

/-- **A singular vector orthogonal to `ȳ₀, …, ȳ₅`**, if `ȳ₀` is orthogonal to all of them. -/
theorem exists_singular (y : Fin 6 → Fin 8 → ZMod 2) (h0 : ∀ j, bF (y 0) (y j) = 0) :
    ∃ u, u ≠ 0 ∧ qF u = 0 ∧ ∀ j, bF u (y j) = 0 := by
  classical
  by_cases hy0 : y 0 = 0
  · -- five constraints: at least eight solutions
    set U := Finset.univ.filter fun u : Fin 8 → ZMod 2 => ∀ j : Fin 5, bF u (y j.succ) = 0
    have hU : 8 ≤ U.card := card_annihilator (fun j : Fin 5 => y j.succ)
    have mem (u : Fin 8 → ZMod 2) (hu : u ∈ U) : ∀ j, bF u (y j) = 0 := by
      intro j
      cases j using Fin.cases with
      | zero => rw [hy0]; exact bF_zero u
      | succ j => exact (Finset.mem_filter.mp hu).2 j
    have add (u v : Fin 8 → ZMod 2) (hu : u ∈ U) (hv : v ∈ U) : u + v ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
        rw [bF_add_left, (Finset.mem_filter.mp hu).2 j, (Finset.mem_filter.mp hv).2 j, add_zero]⟩
    obtain ⟨u, hu, hu0⟩ := exists_mem_not_mem (s := U) {0} (by simp; omega)
    simp only [Finset.mem_singleton] at hu0
    by_cases hqu : qF u = 0
    · exact ⟨u, hu0, hqu, mem u hu⟩
    obtain ⟨v, hv, hv0⟩ := exists_mem_not_mem (s := U) {0, u} (by
      have := Finset.card_le_two (a := (0 : Fin 8 → ZMod 2)) (b := u); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv0
    by_cases hqv : qF v = 0
    · exact ⟨v, hv0.1, hqv, mem v hv⟩
    have huv0 : u + v ≠ 0 := fun h => hv0.2 (by
      have := congrArg (· + v) h; simp only [zero_add] at this
      rw [← this, add_assoc, ← two_smul (ZMod 2) v]; simp [two_zmod])
    by_cases hquv : qF (u + v) = 0
    · exact ⟨u + v, huv0, hquv, mem _ (add u v hu hv)⟩
    obtain ⟨w, hw, hw0⟩ := exists_mem_not_mem (s := U) {0, u, v, u + v} (by
      have := Finset.card_le_four (a := (0 : Fin 8 → ZMod 2)) (b := u) (c := v) (d := u + v); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0
    by_cases hqw : qF w = 0
    · exact ⟨w, hw0.1, hqw, mem w hw⟩
    have char2 (a b : Fin 8 → ZMod 2) (h : a + b = 0) : a = b := by
      have := congrArg (· + b) h; simp only [zero_add] at this
      rw [← this, add_assoc, ← two_smul (ZMod 2) b]; simp [two_zmod]
    have huw0 : u + w ≠ 0 := fun h => hw0.2.1 (char2 u w h).symm
    by_cases hquw : qF (u + w) = 0
    · exact ⟨u + w, huw0, hquw, mem _ (add u w hu hw)⟩
    have hvw0 : v + w ≠ 0 := fun h => hw0.2.2.1 (char2 v w h).symm
    by_cases hqvw : qF (v + w) = 0
    · exact ⟨v + w, hvw0, hqvw, mem _ (add v w hv hw)⟩
    have huvw0 : u + v + w ≠ 0 := fun h => hw0.2.2.2 (char2 (u + v) w h).symm
    refine ⟨u + v + w, huvw0, ?_, mem _ (add _ w (add u v hu hv) hw)⟩
    have e2 := qF_add u w
    have e3 := qF_add v w
    have e4 := qF_add (u + v) w
    rw [bF_add_left] at e4
    rw [zmod2_eq_one hqu, zmod2_eq_one hqw, zmod2_eq_one hquw] at e2
    rw [zmod2_eq_one hqv, zmod2_eq_one hqw, zmod2_eq_one hqvw] at e3
    rw [e4, zmod2_eq_one hquv, zmod2_eq_one hqw]
    linear_combination -e2 - e3
  · by_cases hq : qF (y 0) = 0
    · exact ⟨y 0, hy0, hq, h0⟩
    -- six constraints: at least four solutions, among them `0` and `ȳ₀`
    set U := Finset.univ.filter fun u : Fin 8 → ZMod 2 => ∀ j : Fin 6, bF u (y j) = 0
    have hU : 4 ≤ U.card := card_annihilator y
    obtain ⟨u, hu, hu0⟩ := exists_mem_not_mem (s := U) {0, y 0} (by
      have := Finset.card_le_two (a := (0 : Fin 8 → ZMod 2)) (b := y 0); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu0
    have hbu := (Finset.mem_filter.mp hu).2
    by_cases hqu : qF u = 0
    · exact ⟨u, hu0.1, hqu, hbu⟩
    refine ⟨u + y 0, fun h => hu0.2 ?_, ?_, fun j => by rw [bF_add_left, hbu j, h0 j, add_zero]⟩
    · have := congrArg (· + y 0) h; simp only [zero_add] at this
      rw [← this, add_assoc, ← two_smul (ZMod 2) (y 0)]; simp [two_zmod]
    · rw [qF_add, hbu 0, zmod2_eq_one hqu, zmod2_eq_one hq]
      linear_combination (1 : ZMod 2) * two_zmod

/-! ### The 135 copies of `D₈` -/

/-- The class of entry `k` of `d8Data`. -/
def wv (k : ℕ) (i : Fin 8) : ℤ := ((d8Data.getD k ([], [])).1.getD i.val 0 : ℤ)

/-- The map of entry `k` of `d8Data`. -/
def Nm (k : ℕ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => ((d8Data.getD k ([], [])).2.getD (8 * i.val + j.val) 0 : ℤ) - 2

set_option maxRecDepth 100000 in
theorem Nm_gram : ∀ k < 135, (Nm k)ᵀ * Nm k = (4 : ℤ) • G := by decide +kernel

set_option maxRecDepth 100000 in
theorem Nm_rows : ∀ k < 135, ∀ i j : Fin 8, 2 ∣ Nm k i j - ∑ l, wv k l * G l j := by
  decide +kernel

/-- The vector with entries `a₀, …, a₇`. -/
def vector8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ZMod 2) : Fin 8 → ZMod 2 := ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]

/-- The code `∑ aᵢ 2ⁱ`. -/
def code8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ZMod 2) : ℕ :=
  a₀.val + 2 * a₁.val + 4 * a₂.val + 8 * a₃.val + 16 * a₄.val + 32 * a₅.val + 64 * a₆.val +
    128 * a₇.val

set_option maxRecDepth 100000 in
theorem cover8 : ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ZMod 2, vector8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ ≠ 0 →
    qF (vector8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = 0 →
    d8Idx.getD (code8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) 0 < 135 ∧ ∀ i,
      ((wv (d8Idx.getD (code8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) 0) i : ℤ) : ZMod 2) =
      vector8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ i := by
  decide +kernel

/-- **Every nonzero singular class is one of the 135.** -/
theorem cover (u : Fin 8 → ZMod 2) (hu : u ≠ 0) (hq : qF u = 0) :
    ∃ k < 135, ∀ i, ((wv k i : ℤ) : ZMod 2) = u i := by
  have e : u = vector8 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) := by
    funext i; fin_cases i <;> rfl
  rw [e] at hu hq ⊢
  exact ⟨_, (cover8 _ _ _ _ _ _ _ _ hu hq).1, (cover8 _ _ _ _ _ _ _ _ hu hq).2⟩

/-! ### Representation by `I₈` -/

theorem gram_entry {m : ℕ} (Y : Matrix (Fin 8) (Fin m) ℤ) (a b : Fin m) :
    (Yᵀ * G * Y) a b = (fun i => Y i a) ⬝ᵥ (G *ᵥ fun i => Y i b) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cast_dvd_two {x : ℤ} : (x : ZMod 2) = 0 ↔ 2 ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x 2

/-- **Kim–Oh's `2`-adic step, globally.** If the first of six vectors of `E₈` has even inner
products with all of them, the lattice they span is represented by `I₈`. -/
theorem exists_represents_I8 (Y : Matrix (Fin 8) (Fin 6) ℤ) (h0 : ∀ j, 2 ∣ (Yᵀ * G * Y) 0 j) :
    ∃ Z : Matrix (Fin 8) (Fin 6) ℤ, Zᵀ * Z = Yᵀ * G * Y := by
  set y : Fin 6 → Fin 8 → ZMod 2 := fun j i => (Y i j : ZMod 2)
  have hy (j : Fin 6) : bF (y 0) (y j) = 0 := by
    have := bF_cast (fun i => Y i 0) (fun i => Y i j)
    rw [← gram_entry] at this
    simp only [y]; rw [this]; exact cast_dvd_two.mpr (h0 j)
  obtain ⟨u, hu0, hqu, hbu⟩ := exists_singular y hy
  obtain ⟨k, hk, hku⟩ := cover u hu0 hqu
  have hwu : (fun i => ((wv k i : ℤ) : ZMod 2)) = u := funext hku
  -- every column has even inner product with the class
  have hcol (j : Fin 6) : 2 ∣ ∑ l, (∑ i, wv k i * G i l) * Y l j := by
    have h := bF_cast (wv k) (fun i => Y i j)
    rw [hwu] at h
    rw [hbu j, eq_comm, cast_dvd_two] at h
    convert h using 1
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hdiv (i : Fin 8) (j : Fin 6) : 2 ∣ (Nm k * Y) i j := by
    rw [Matrix.mul_apply]
    have : (∑ l, Nm k i l * Y l j) = ∑ l, (Nm k i l - ∑ i', wv k i' * G i' l) * Y l j +
        ∑ l, (∑ i', wv k i' * G i' l) * Y l j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (Nm_rows k hk i l) _) (hcol j)
  refine ⟨Matrix.of fun i j => (Nm k * Y) i j / 2, ?_⟩
  have hNY : Nm k * Y = (2 : ℤ) • Matrix.of fun i j => (Nm k * Y) i j / 2 := by
    ext i j; simp [Int.mul_ediv_cancel' (hdiv i j)]
  have key : (Nm k * Y)ᵀ * (Nm k * Y) = (4 : ℤ) • (Yᵀ * G * Y) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Nm k)ᵀ, Nm_gram k hk, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc Yᵀ G Y]
  rw [hNY, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at key
  ext i j
  have := congrFun (congrFun key i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  linarith

end KimKimOh.KimOh9
