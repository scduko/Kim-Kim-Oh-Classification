import KimKimOh.Classification.Sufficiency7.E7A1Data
import KimKimOh.Genus.KimOh9D8

/-!
# Sublattices of `E₈` of rank at most 7 lie in `E₇ ⊥ A₁` or in `D₈`

Let `y₀, …, y₆ ∈ E₈`. There is a class `w ≠ 0` of `E₈ / 2E₈` with `B(w, yⱼ)` even for all `j`
(`KimOh9.card_annihilator`), so the `yⱼ` lie in `{x : B(w, x) even}`. If `w` is singular, this is a
copy of `D₈ ⊂ I₈` (the 135 maps of `KimOh9.d8Data`); otherwise it is `E₇(r) ⊥ A₁ r` for a root
`r ∈ w`, which `E₇ ⊥ I₂` represents (the 120 maps of `e7a1Data`). Both cases are
`represents_of_classMap`: if `Nᵀ K N = 4 G` and the rows of `N` are multiples of `wᵀ G` modulo 2,
then `x ↦ N x / 2` maps `{x : B(w, x) even}` into `K` (`represents_E8_corank`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

open KimOh9

/-- The Cartan matrix of `E₇` (the Gram matrix of `rootE7`). -/
def G7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0; 0, -1, -1, 2, -1, 0, 0;
    0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, -1, 2]

/-- `E₇ ⊥ I₂`. -/
def K9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-! ### The 120 copies of `E₇ ⊥ A₁` -/

/-- The class of entry `k` of `e7a1Data`. -/
def wv7 (k : ℕ) (i : Fin 8) : ℤ := ((e7a1Data.getD k ([], [], [])).1.getD i.val 0 : ℤ)

/-- The map of entry `k` of `e7a1Data`. -/
def Mm (k : ℕ) : Matrix (Fin 9) (Fin 8) ℤ :=
  Matrix.of fun i j => ((e7a1Data.getD k ([], [], [])).2.1.getD (8 * i.val + j.val) 0 : ℤ) - 6

/-- The flags of entry `k` of `e7a1Data`. -/
def fl (k : ℕ) (i : Fin 9) : ℤ := ((e7a1Data.getD k ([], [], [])).2.2.getD i.val 0 : ℤ)

set_option maxRecDepth 100000 in
theorem Mm_gram : ∀ k < 120, (Mm k)ᵀ * K9 * Mm k = (4 : ℤ) • G := by decide +kernel

set_option maxRecDepth 100000 in
theorem Mm_rows : ∀ k < 120, ∀ i : Fin 9, ∀ j : Fin 8, 2 ∣ Mm k i j - fl k i * ∑ l,
    wv7 k l * G l j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cover7_8 : ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ZMod 2, qF (vector8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = 1 →
    e7a1Idx.getD (code8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) 0 < 120 ∧ ∀ i,
      ((wv7 (e7a1Idx.getD (code8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) 0) i : ℤ) : ZMod 2) =
        vector8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ i := by
  decide +kernel

/-- **Every nonsingular class is one of the 120.** -/
theorem cover7 (u : Fin 8 → ZMod 2) (hq : qF u = 1) : ∃ k < 120, ∀ i,
    ((wv7 k i : ℤ) : ZMod 2) = u i := by
  have e : u = vector8 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) := by
    funext i; fin_cases i <;> rfl
  rw [e] at hq ⊢
  exact ⟨_, (cover7_8 _ _ _ _ _ _ _ _ hq).1, (cover7_8 _ _ _ _ _ _ _ _ hq).2⟩

/-! ### Halving -/

/-- **Halving.** If `Nᵀ K N = 4 G`, the rows of `N` are multiples of `wᵀ G` modulo 2, and the
columns of `Y` have even inner products with `w`, then `K` represents `Yᵀ G Y` (by `N Y / 2`). -/
theorem represents_of_classMap {r m : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (N : Matrix (Fin r) (Fin 8) ℤ)
    (hN : Nᵀ * K * N = (4 : ℤ) • G) (w : Fin 8 → ℤ) (f : Fin r → ℤ)
    (hrows : ∀ i j, 2 ∣ N i j - f i * ∑ l, w l * G l j) (Y : Matrix (Fin 8) (Fin m) ℤ)
    (hY : ∀ j, 2 ∣ ∑ l, (∑ i, w i * G i l) * Y l j) :
    ∃ Z : Matrix (Fin r) (Fin m) ℤ, Zᵀ * K * Z = Yᵀ * G * Y := by
  have hdiv (i : Fin r) (j : Fin m) : 2 ∣ (N * Y) i j := by
    rw [Matrix.mul_apply]
    have : (∑ l, N i l * Y l j) = ∑ l, (N i l - f i * ∑ i', w i' * G i' l) * Y l j +
        f i * ∑ l, (∑ i', w i' * G i' l) * Y l j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (hrows i l) _)
        (dvd_mul_of_dvd_right (hY j) _)
  refine ⟨Matrix.of fun i j => (N * Y) i j / 2, ?_⟩
  have hNY : N * Y = (2 : ℤ) • Matrix.of fun i j => (N * Y) i j / 2 := by
    ext i j; simp [Int.mul_ediv_cancel' (hdiv i j)]
  have key : (N * Y)ᵀ * K * (N * Y) = (4 : ℤ) • (Yᵀ * G * Y) := by
    rw [transpose_mul, show Yᵀ * Nᵀ * K * (N * Y) = Yᵀ * (Nᵀ * K * N) * Y by
      simp only [Matrix.mul_assoc], hN, Matrix.mul_smul, Matrix.smul_mul]
  rw [hNY, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at key
  ext i j
  have := congrFun (congrFun key i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  linarith

/-- The columns of `Y` have even inner products with a class `w` orthogonal to them modulo 2. -/
theorem even_inner {m : ℕ} (Y : Matrix (Fin 8) (Fin m) ℤ) (w : Fin 8 → ℤ)
    (h : ∀ j, bF (fun i => (w i : ZMod 2)) (fun i => (Y i j : ZMod 2)) = 0) (j : Fin m) :
    2 ∣ ∑ l, (∑ i, w i * G i l) * Y l j := by
  have h' := bF_cast w (fun i => Y i j)
  rw [h j, eq_comm, cast_dvd_two] at h'
  convert h' using 1
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Sublattices of `E₈` of rank at most 7** are represented by `E₇ ⊥ I₂` or by `I₈`. -/
theorem represents_E8_corank (Y : Matrix (Fin 8) (Fin 7) ℤ) :
    (∃ Z : Matrix (Fin 9) (Fin 7) ℤ, Zᵀ * K9 * Z = Yᵀ * G * Y) ∨
      ∃ Z : Matrix (Fin 8) (Fin 7) ℤ, Zᵀ * Z = Yᵀ * G * Y := by
  classical
  set y : Fin 7 → Fin 8 → ZMod 2 := fun j i => (Y i j : ZMod 2)
  obtain ⟨u, hu, hu0⟩ :=
      Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two (by simpa using card_annihilator y))
      (0 : Fin 8 → ZMod 2)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  by_cases hq : qF u = 0
  · obtain ⟨k, hk, hku⟩ := cover u hu0 hq
    have hw : (fun i => ((wv k i : ℤ) : ZMod 2)) = u := funext hku
    right
    obtain ⟨Z, hZ⟩ :=
      represents_of_classMap 1 (Nm k) (by rw [Matrix.mul_one]; exact Nm_gram k hk) (wv k)
      (fun _ => 1) (fun i j => by simpa using Nm_rows k hk i j) Y
      (even_inner Y (wv k) fun j => by rw [hw]; exact hu j)
    exact ⟨Z, by simpa using hZ⟩
  · obtain ⟨k, hk, hku⟩ := cover7 u (zmod2_eq_one hq)
    have hw : (fun i => ((wv7 k i : ℤ) : ZMod 2)) = u := funext hku
    left
    exact represents_of_classMap K9 (Mm k) (Mm_gram k hk) (wv7 k) (fl k) (Mm_rows k hk) Y
      (even_inner Y (wv7 k) fun j => by rw [hw]; exact hu j)

end KimKimOh.Classification.Sufficiency7
