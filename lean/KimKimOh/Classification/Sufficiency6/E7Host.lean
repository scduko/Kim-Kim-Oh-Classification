import KimKimOh.Classification.Sufficiency6.E6Rep
import KimKimOh.Genus.E6I2.Genus
import KimKimOh.Classification.Sufficiency7.A2I8Case

/-!
# Index-`p` sublattices of `E₇`

For a covector `s` and `p = 2, 3`, `L_s = {z ∈ E₇ : s·z ≡ 0 (mod p)}`; `Host p s P` says that `L_s`
has a basis `N` (with `N M = p` and `M ≡ c ⊗ s (mod p)`) whose Gram matrix has the property `P`.
Then every `Aᵀ G7 A` with the columns of `A` in `L_s` is `Yᵀ (Nᵀ G7 N) Y` (`Host.lift`). `Host` is
preserved by the simple reflections (`Host.refl`, acting on `s` by `sᵢᵀ`) and depends only on `s`
modulo `p` (`Host.congr`), so it suffices to check it on representatives of the Weyl orbits (the
roots below) and to cover every class by a forest of simple reflections (`forest`, `Bar3`, `Bar2`;
the forests are in `Classification/Sufficiency6/E7Forests.lean`). For `p = 3`, `s = G7 x`.

* `p = 3`, `x` isotropic (`B(x, x) ≡ 0`, two orbits with `E₇_x ≅ E₆ ⊥ ⟨6⟩` and `A₂ ⊥ A₅`, roots
  `x_w`, `x_y`): `E₇_x` is represented by `E₆ ⊥ I₄` (`PE`).
* `p = 3`, `x` anisotropic (three orbits with root systems `A₁ ⊕ D₅`, `A₆`, `D₆`): `E₇_x` is
  represented by `⟨3⟩ ⊥ I₇` modulo 3 (`P3`).
* `p = 2`, `s·r ≡ 1` for the radical `r = (0, 1, 0, 0, 1, 0, 1)` of `E₇` modulo 2 (two orbits with
  `L_s ≅ A₇` and root system `E₆`): `L_s` is represented by `⟨3⟩ ⊥ I₇` modulo 8, up to `4 (U + Uᵀ)`
  (`P2`).

The data are checked by `scripts/classification/oh6/e7_host.py` (`e7_host.json`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency6

open E6I2 (sM7 sM7_sq sM7_gram codeVector3 g3I7)

/-! ### Hosts -/

/-- `L_s = {z : s·z ≡ 0 (mod p)}` has a basis `N` whose Gram matrix has the property `P`. -/
def Host (p : ℤ) (s : Fin 7 → ℤ) (P : Matrix (Fin 7) (Fin 7) ℤ → Prop) : Prop :=
  ∃ (N M : Matrix (Fin 7) (Fin 7) ℤ) (c : Fin 7 → ℤ),
    N * M = p • 1 ∧ (∀ i a, p ∣ M i a - c i * s a) ∧
    P (Nᵀ * Classification.Sufficiency7.G7 * N)

/-- **Lifting**: the lattices with a basis in `L_s` are represented by the Gram matrix of `L_s`. -/
theorem Host.lift {p : ℤ} {s : Fin 7 → ℤ} {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} (h : Host p s P)
    (hp : p ≠ 0) {n : ℕ} (A : Matrix (Fin 7) (Fin n) ℤ) (hA : ∀ j, p ∣ ∑ a, s a * A a j) :
    ∃ (G : Matrix (Fin 7) (Fin 7) ℤ) (Y : Matrix (Fin 7) (Fin n) ℤ),
        P G ∧ Aᵀ * Classification.Sufficiency7.G7 * A = Yᵀ * G * Y := by
  obtain ⟨N, M, c, hNM, hM, hP⟩ := h
  obtain ⟨Y, hY⟩ := Classification.Sufficiency7.exists_lift hp hNM hM A hA
  exact ⟨_, Y, hP, by rw [← hY]; simp only [transpose_mul, Matrix.mul_assoc]⟩

/-- `Host` is preserved by the simple reflections. -/
theorem Host.refl {p : ℤ} {s : Fin 7 → ℤ} {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} (h : Host p s P)
    (i : Fin 7) : Host p ((sM7 i)ᵀ *ᵥ s) P := by
  obtain ⟨N, M, c, hNM, hM, hP⟩ := h
  refine ⟨sM7 i * N, M * sM7 i, c, ?_, fun a b => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, hNM, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul,
      sM7_sq]
  · have e : (M * sM7 i) a b - c a * ((sM7 i)ᵀ *ᵥ s) b = ∑ m, (M a m - c a * s m) * sM7 i m b := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_left (hM a m) _
  · have e : (sM7 i * N)ᵀ * Classification.Sufficiency7.G7 * (sM7 i * N) =
      Nᵀ * ((sM7 i)ᵀ * Classification.Sufficiency7.G7 * sM7 i) * N := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rwa [e, sM7_gram]

/-- `Host` depends only on `s` modulo `p`. -/
theorem Host.congr {p : ℤ} {s s' : Fin 7 → ℤ} {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} (h : Host p s P)
    (hs : ∀ a, p ∣ s a - s' a) : Host p s' P := by
  obtain ⟨N, M, c, hNM, hM, hP⟩ := h
  refine ⟨N, M, c, hNM, fun i a => ?_, hP⟩
  have := dvd_add (hM i a) (dvd_mul_of_dvd_right (hs a) (c i))
  convert this using 1
  ring

/-! ### Forests -/

/-- **Forests**: a property preserved by the steps holds on a forest of steps from its roots. -/
theorem forest {α : Type*} (Q : α → Prop) (dec : ℕ → α) (step : ℕ → α → α)
    (hstep : ∀ r u, Q u → Q (step r u)) (codes par refl : List ℕ) (m len : ℕ)
    (hroot : ∀ k < m, Q (dec (codes.getD k 0)))
    (htree : ∀ k < len, m ≤ k → par.getD k 0 < k ∧
      step (refl.getD k 0) (dec (codes.getD (par.getD k 0) 0)) = dec (codes.getD k 0)) :
    ∀ k < len, Q (dec (codes.getD k 0)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases Nat.lt_or_ge k m with h | h
  · exact hroot k h
  · obtain ⟨hp, he⟩ := htree k hk h
    rw [← he]
    exact hstep _ _ (ih _ hp (by omega))

theorem castN_mulVec {N : ℕ} (M : Matrix (Fin 7) (Fin 7) ℤ) (v : Fin 7 → ℤ) :
    (M.map (Int.castRingHom (ZMod N))) *ᵥ (fun i => (v i : ZMod N)) =
    fun i => ((M *ᵥ v) i : ZMod N) := by
  ext i; simp [mulVec, dotProduct]

theorem castN_eq {N : ℕ} {v v' : Fin 7 → ℤ}
    (h : (fun i => (v i : ZMod N)) = fun i => (v' i : ZMod N))
    (a : Fin 7) : (N : ℤ) ∣ v' a - v a :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp (congrFun h a)

/-- The reflection `sᵢ` modulo `N`, with the index taken modulo 7. -/
def stepM (N r : ℕ) (u : Fin 7 → ZMod N) : Fin 7 → ZMod N :=
  (sM7 ⟨r % 7, Nat.mod_lt _ (by norm_num)⟩).map (Int.castRingHom (ZMod N)) *ᵥ u

/-- The transposed reflection `sᵢᵀ` modulo `N`. -/
def stepT (N r : ℕ) (u : Fin 7 → ZMod N) : Fin 7 → ZMod N :=
  (sM7 ⟨r % 7, Nat.mod_lt _ (by norm_num)⟩)ᵀ.map (Int.castRingHom (ZMod N)) *ᵥ u

/-- Hosts of every lift of a class `u` of `E₇/3E₇` (with `s = G7 x`). -/
def Bar3 (P : Matrix (Fin 7) (Fin 7) ℤ → Prop) (u : Fin 7 → ZMod 3) : Prop :=
  ∀ x : Fin 7 → ℤ, (fun i => (x i : ZMod 3)) = u → Host 3 (Classification.Sufficiency7.G7 *ᵥ x) P

theorem bar3_of_host {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} {x : Fin 7 → ℤ}
    (h : Host 3 (Classification.Sufficiency7.G7 *ᵥ x) P) :
    Bar3 P fun i => (x i : ZMod 3) := by
  intro x' hx'
  refine h.congr fun a => ?_
  have hd : ∀ k, (3 : ℤ) ∣ x k - x' k := fun k => by exact_mod_cast castN_eq hx' k
  rw [← Pi.sub_apply, ← mulVec_sub]
  simp only [mulVec, dotProduct, Pi.sub_apply]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hd j) _

theorem Bar3.refl {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} (i : Fin 7) {u : Fin 7 → ZMod 3}
    (h : Bar3 P u) :
    Bar3 P ((sM7 i).map (Int.castRingHom (ZMod 3)) *ᵥ u) := by
  intro x hx
  have h1 : (fun k => ((sM7 i *ᵥ x) k : ZMod 3)) = u := by
    rw [← castN_mulVec, hx, mulVec_mulVec, ← Matrix.map_mul, sM7_sq,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have h2 := (h _ h1).refl i
  rwa [mulVec_mulVec, mulVec_mulVec, sM7_gram] at h2

theorem Bar3.step {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} (r : ℕ) {u : Fin 7 → ZMod 3}
    (h : Bar3 P u) :
    Bar3 P (stepM 3 r u) :=
  h.refl _

/-- Hosts of every lift of a class `u` of covectors modulo 2. -/
def Bar2 (P : Matrix (Fin 7) (Fin 7) ℤ → Prop) (u : Fin 7 → ZMod 2) : Prop :=
  ∀ f : Fin 7 → ℤ, (fun i => (f i : ZMod 2)) = u → Host 2 f P

theorem bar2_of_host {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} {f : Fin 7 → ℤ} (h : Host 2 f P) :
    Bar2 P fun i => (f i : ZMod 2) := fun f' hf' =>
  h.congr fun a => by exact_mod_cast castN_eq hf' a

theorem Bar2.refl {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} (i : Fin 7) {u : Fin 7 → ZMod 2}
    (h : Bar2 P u) :
    Bar2 P ((sM7 i)ᵀ.map (Int.castRingHom (ZMod 2)) *ᵥ u) := by
  intro f hf
  have h1 : (fun k => (((sM7 i)ᵀ *ᵥ f) k : ZMod 2)) = u := by
    rw [← castN_mulVec, hf, mulVec_mulVec, ← Matrix.map_mul, ← transpose_mul, sM7_sq,
      transpose_one, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have h2 := (h _ h1).refl i
  rwa [mulVec_mulVec, ← transpose_mul, sM7_sq, transpose_one, one_mulVec] at h2

theorem Bar2.step {P : Matrix (Fin 7) (Fin 7) ℤ → Prop} (r : ℕ) {u : Fin 7 → ZMod 2}
    (h : Bar2 P u) :
    Bar2 P (stepT 2 r u) :=
  h.refl _

/-- The code `∑ uᵢ Nⁱ` of a vector modulo `N`. -/
def codeN (N : ℕ) (u : Fin 7 → ZMod N) : ℕ := ∑ i, (u i).val * N ^ (i : ℕ)

/-- The vector modulo 2 with code `n = ∑ uᵢ 2ⁱ`. -/
def codeVector2 (n : ℕ) : Fin 7 → ZMod 2 := fun i => ((n / 2 ^ i.val % 2 : ℕ) : ZMod 2)

theorem codeN_three (u : Fin 7 → ZMod 3) : codeN 3 u < 2187 ∧ codeVector3 (codeN 3 u) = u := by
  have h0 := ZMod.val_lt (u 0); have h1 := ZMod.val_lt (u 1); have h2 := ZMod.val_lt (u 2)
  have h3 := ZMod.val_lt (u 3); have h4 := ZMod.val_lt (u 4); have h5 := ZMod.val_lt (u 5)
  have h6 := ZMod.val_lt (u 6)
  have e : codeN 3 u = (u 0).val * 1 + (u 1).val * 3 + (u 2).val * 9 + (u 3).val * 27 +
      (u 4).val * 81 +
      (u 5).val * 243 + (u 6).val * 729 := by
    rw [codeN, Fin.sum_univ_seven]; rfl
  refine ⟨by omega, ?_⟩
  funext j
  fin_cases j
  · show ((codeN 3 u / 1 % 3 : ℕ) : ZMod 3) = u 0
    rw [show codeN 3 u / 1 % 3 = (u 0).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 3 u / 3 % 3 : ℕ) : ZMod 3) = u 1
    rw [show codeN 3 u / 3 % 3 = (u 1).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 3 u / 9 % 3 : ℕ) : ZMod 3) = u 2
    rw [show codeN 3 u / 9 % 3 = (u 2).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 3 u / 27 % 3 : ℕ) : ZMod 3) = u 3
    rw [show codeN 3 u / 27 % 3 = (u 3).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 3 u / 81 % 3 : ℕ) : ZMod 3) = u 4
    rw [show codeN 3 u / 81 % 3 = (u 4).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 3 u / 243 % 3 : ℕ) : ZMod 3) = u 5
    rw [show codeN 3 u / 243 % 3 = (u 5).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 3 u / 729 % 3 : ℕ) : ZMod 3) = u 6
    rw [show codeN 3 u / 729 % 3 = (u 6).val by omega, ZMod.natCast_zmod_val]

theorem codeN_two (u : Fin 7 → ZMod 2) : codeN 2 u < 128 ∧ codeVector2 (codeN 2 u) = u := by
  have h0 := ZMod.val_lt (u 0); have h1 := ZMod.val_lt (u 1); have h2 := ZMod.val_lt (u 2)
  have h3 := ZMod.val_lt (u 3); have h4 := ZMod.val_lt (u 4); have h5 := ZMod.val_lt (u 5)
  have h6 := ZMod.val_lt (u 6)
  have e : codeN 2 u = (u 0).val * 1 + (u 1).val * 2 + (u 2).val * 4 + (u 3).val * 8 +
      (u 4).val * 16 +
      (u 5).val * 32 + (u 6).val * 64 := by
    rw [codeN, Fin.sum_univ_seven]; rfl
  refine ⟨by omega, ?_⟩
  funext j
  fin_cases j
  · show ((codeN 2 u / 1 % 2 : ℕ) : ZMod 2) = u 0
    rw [show codeN 2 u / 1 % 2 = (u 0).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 2 u / 2 % 2 : ℕ) : ZMod 2) = u 1
    rw [show codeN 2 u / 2 % 2 = (u 1).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 2 u / 4 % 2 : ℕ) : ZMod 2) = u 2
    rw [show codeN 2 u / 4 % 2 = (u 2).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 2 u / 8 % 2 : ℕ) : ZMod 2) = u 3
    rw [show codeN 2 u / 8 % 2 = (u 3).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 2 u / 16 % 2 : ℕ) : ZMod 2) = u 4
    rw [show codeN 2 u / 16 % 2 = (u 4).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 2 u / 32 % 2 : ℕ) : ZMod 2) = u 5
    rw [show codeN 2 u / 32 % 2 = (u 5).val by omega, ZMod.natCast_zmod_val]
  · show ((codeN 2 u / 64 % 2 : ℕ) : ZMod 2) = u 6
    rw [show codeN 2 u / 64 % 2 = (u 6).val by omega, ZMod.natCast_zmod_val]

/-- From membership in a forest. -/
theorem of_mem {α : Type*} (Q : α → Prop) (dec : ℕ → α) (codes : List ℕ)
    (hall : ∀ k < codes.length, Q (dec (codes.getD k 0))) {n : ℕ} (hn : n ∈ codes) : Q (dec n) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hn
  have := hall k hk
  rwa [List.getD_eq_getElem _ _ hk] at this

/-! ### The properties -/

/-- `E₆ ⊥ I₄` represents `G`. -/
def PE (G : Matrix (Fin 7) (Fin 7) ℤ) : Prop :=
  ∃ (C : Matrix (Fin 6) (Fin 7) ℤ) (D : Matrix (Fin 4) (Fin 7) ℤ), Cᵀ * G6 * C + Dᵀ * D = G

/-- `⟨3⟩ ⊥ I₇` represents `G` modulo 3. -/
def P3 (G : Matrix (Fin 7) (Fin 7) ℤ) : Prop :=
  ∃ (Ψ : Matrix (Fin 8) (Fin 7) ℤ) (E : Matrix (Fin 7) (Fin 7) ℤ), Ψᵀ * g3I7 * Ψ = G + (3 : ℤ) • E

/-- `⟨3⟩ ⊥ I₇` represents `G` modulo `4 (U + Uᵀ)`. -/
def P2 (G : Matrix (Fin 7) (Fin 7) ℤ) : Prop :=
  ∃ (Ψ : Matrix (Fin 8) (Fin 7) ℤ) (U : Matrix (Fin 7) (Fin 7) ℤ),
      Ψᵀ * g3I7 * Ψ = G + (4 : ℤ) • (U + Uᵀ)

/-! ### The roots -/

/-- The root `w = 2ω₇` (`E₇_w ≅ E₆ ⊥ ⟨6⟩`). -/
def x_w : Fin 7 → ℤ :=
  ![2, 3, 4, 6, 5, 4, 3]

def N_w : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 2; 0, 0, 0, 1, 1, 1, 3; 0, 1, 1, 1, 1, 1, 4; 0, 0, 1, 1, 1, 1, 6;
      0, 0, 0, 1, 0, 1, 5; 0, 0, 0, 0, 0, 1, 4; 0, 0, 0, 0, 0, 0, 3]

def M_w : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 0, 0, 0, 0, 0, -2; 0, 0, 3, -3, 0, 0, 2; 0, -3, 0, 3, 0, 0, -3; 0, 0, 0, 0, 3, -3, -1;
      0, 3, 0, 0, -3, 0, 2; 0, 0, 0, 0, 0, 3, -4; 0, 0, 0, 0, 0, 0, 1]

def c_w : Fin 7 → ℤ :=
  ![2, 1, 0, 1, 1, 1, 2]

def C_w : Matrix (Fin 6) (Fin 7) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0; -2, 1, 1, 1, 1, 1, 0; -2, 0, 0, 1, 1, 1, 0; -3, 0, 1, 1, 1, 1, 0;
      -2, 0, 0, 1, 0, 1, 0; -1, 0, 0, 0, 0, 1, 0]

def D_w : Matrix (Fin 4) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, -2]

/-- The root `E₇_y ≅ A₂ ⊥ A₅`. -/
def x_y : Fin 7 → ℤ :=
  ![-3, -4, -6, -8, -6, -4, -2]

def N_y : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 2; 0, 1, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 3; 0, 0, 1, 1, 1, 1, 4;
      0, 0, 0, 1, 1, 1, 3; 0, 0, 0, 0, 1, 1, 2; 0, 0, 0, 0, 0, 1, 1]

def M_y : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 0, -2, 0, 0, 0, 0; 0, 3, -2, 0, 0, 0, 0; 0, 0, -1, 3, -3, 0, 0; 0, 0, -1, 0, 3, -3, 0;
      0, 0, -1, 0, 0, 3, -3; 0, 0, -1, 0, 0, 0, 3; 0, 0, 1, 0, 0, 0, 0]

def c_y : Fin 7 → ℤ :=
  ![2, 2, 1, 1, 1, 1, 2]

def C_y : Matrix (Fin 6) (Fin 7) ℤ :=
  !![0, -1, 0, 0, 0, 1, 0; 0, -2, 1, 1, 1, 1, 0; 0, -2, 0, 0, 1, 1, 0; 0, -3, 0, 1, 1, 1, 0;
      0, -2, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0]

def D_y : Matrix (Fin 4) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1; -1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, -1]

/-- The root root system `A₁ ⊕ D₅`. -/
def x_a1d5 : Fin 7 → ℤ :=
  ![-2, -3, -4, -6, -5, -4, -2]

def N_a1d5 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 2; 0, 0, 0, 1, 1, 0, 2; 0, 1, 1, 1, 1, 0, 3; 0, 0, 1, 1, 1, 0, 4;
      0, 0, 0, 1, 0, 0, 4; 0, 0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 0, 1, 2]

def M_a1d5 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 0, 0, 0, 0, -2, 0; 0, 0, 3, -3, 0, 1, 0; 0, -3, 0, 3, 0, -2, 0; 0, 0, 0, 0, 3, -4, 0;
      0, 3, 0, 0, -3, 2, 0; 0, 0, 0, 0, 0, -2, 3; 0, 0, 0, 0, 0, 1, 0]

def c_a1d5 : Fin 7 → ℤ :=
  ![2, 2, 2, 1, 1, 2, 2]

def Psi_a1d5 : Matrix (Fin 8) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 2; 0, 0, 0, 0, 0, 1, 2; 0, 0, 0, 0, 1, 0, 1;
      0, 0, 0, 1, 2, 0, 0; 0, 1, 1, 0, 2, 0, 0; 1, 0, 2, 0, 1, 0, 1; 1, 2, 0, 2, 1, 0, 0]

def E_a1d5 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, 1, 1, 1, 0, 0; 1, 1, 0, 1, 1, 0, 0; 1, 0, 1, 0, 1, 0, 1; 1, 1, 0, 1, 1, 0, 0;
      1, 1, 1, 1, 3, 0, 1; 0, 0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 1, 1, 2]

/-- The root root system `A₆`. -/
def x_a6 : Fin 7 → ℤ :=
  ![-3, -5, -6, -9, -7, -5, -3]

def N_a6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 2, 1; 0, 1, 1, 1, 1, 3, 1; 0, 0, 1, 1, 1, 4, 2;
      0, 0, 0, 1, 1, 3, 1; 0, 0, 0, 0, 1, 2, 0; 0, 0, 0, 0, 0, 1, -1]

def M_a6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, -2, 0, 0, 0, 0, -2; 0, 2, 3, -3, 0, 0, -1; 0, -2, 0, 3, -3, 0, 1; 0, -2, 0, 0, 3, -3, 1;
      0, -2, 0, 0, 0, 3, -2; 0, 1, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, -2]

def c_a6 : Fin 7 → ℤ :=
  ![2, 1, 2, 2, 2, 2, 2]

def Psi_a6 : Matrix (Fin 8) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 1; 0, 0, 0, 1, 0, 1, 1;
      0, 0, 0, 1, 1, 0, 1; 0, 1, 1, 2, 2, 2, 0; 1, 0, 2, 1, 1, 2, 2; 1, 2, 0, 1, 1, 2, 0]

def E_a6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, 1, 1, 1, 1, 1; 1, 1, 0, 1, 1, 2, 0; 1, 0, 1, 1, 1, 2, 1; 1, 1, 1, 2, 2, 3, 1;
      1, 1, 1, 2, 2, 3, 1; 1, 2, 2, 3, 3, 4, 2; 1, 0, 1, 1, 1, 2, 1]

/-- The root root system `D₆`. -/
def x_d6 : Fin 7 → ℤ :=
  ![-4, -4, -6, -8, -6, -4, -2]

def N_d6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 3; 1, 0, 0, 0, 0, 0, 4; 0, 0, 1, 0, 0, 0, 5; 0, 1, 1, 1, 1, 1, 7;
      0, 0, 0, 1, 1, 1, 6; 0, 0, 0, 0, 1, 1, 4; 0, 0, 0, 0, 0, 1, 2]

def M_d6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-4, 3, 0, 0, 0, 0, 0; 4, 0, -3, 3, -3, 0, 0; -5, 0, 3, 0, 0, 0, 0; -2, 0, 0, 0, 3, -3, 0;
      -2, 0, 0, 0, 0, 3, -3; -2, 0, 0, 0, 0, 0, 3; 1, 0, 0, 0, 0, 0, 0]

def c_d6 : Fin 7 → ℤ :=
  ![2, 1, 1, 1, 1, 1, 1]

def Psi_d6 : Matrix (Fin 8) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 2; 0, 0, 0, 0, 1, 0, 2;
      0, 0, 0, 1, 0, 0, 2; 0, 1, 1, 0, 0, 0, 1; 1, 0, 2, 0, 0, 0, 2; 1, 2, 0, 2, 2, 2, 2]

def E_d6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, 1, 1, 1, 1, 1; 1, 1, 0, 1, 1, 1, 2; 1, 0, 1, 0, 0, 0, 2; 1, 1, 0, 1, 1, 1, 2;
      1, 1, 0, 1, 1, 1, 2; 1, 1, 0, 1, 1, 1, 2; 1, 2, 2, 2, 2, 2, 5]

/-- The root `L ≅ A₇`. -/
def f_tA7 : Fin 7 → ℤ :=
  ![0, 0, 0, 0, 1, 0, 0]

def N_tA7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 1, -1, -1; 0, 1, 1, 1, 1, -1, -1; 0, 0, 1, 1, 2, -2, -2;
      0, 0, 0, 0, 2, -2, -2; 0, 0, 0, 0, 2, -1, -1; 0, 0, 0, 0, 1, -1, 0]

def M_tA7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0; 0, 0, 2, -2, 1, 0, 0; 0, -2, 0, 2, -1, 0, 0; 0, 2, 0, 0, -1, 0, 0;
      0, 0, 0, 0, -1, 2, 0; 0, 0, 0, 0, -1, 2, -2; 0, 0, 0, 0, -1, 0, 2]

def c_tA7 : Fin 7 → ℤ :=
  ![0, 1, 1, 1, 1, 1, 1]

def Psi_tA7 : Matrix (Fin 8) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, -1, -1; 1, -1, -1, -1, 0, 0, 1;
      -1, 0, 0, 0, 1, -1, 0; 0, 0, 0, 1, 0, 0, 1; 0, 0, 1, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 1]

def U_tA7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2]

/-- The root root system `E₆`. -/
def f_tE6 : Fin 7 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 1]

def N_tE6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 2; 0, 0, 0, 1, 1, 1, 2; 0, 1, 1, 1, 1, 1, 3; 0, 0, 1, 1, 1, 1, 4;
      0, 0, 0, 1, 0, 1, 4; 0, 0, 0, 0, 0, 1, 3; 0, 0, 0, 0, 0, 0, 2]

def M_tE6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 0, 0, 0, 0, 0, -2; 0, 0, 2, -2, 0, 0, 1; 0, -2, 0, 2, 0, 0, -2; 0, 0, 0, 0, 2, -2, -1;
      0, 2, 0, 0, -2, 0, 2; 0, 0, 0, 0, 0, 2, -3; 0, 0, 0, 0, 0, 0, 1]

def c_tE6 : Fin 7 → ℤ :=
  ![0, 1, 0, 1, 0, 1, 1]

def Psi_tE6 : Matrix (Fin 8) (Fin 7) ℤ :=
  !![0, 0, 0, 1, 0, -1, 2; 0, 0, 0, -1, 0, 0, -1; 0, 0, 0, 0, -1, -1, 1; 1, -1, -1, -1, -1, 0, 0;
      -1, 0, 0, 0, 0, 1, -1; 0, 0, 0, 2, 0, 2, 2; 0, 0, 1, -1, 0, 0, -1; 0, 1, 0, 0, 0, 1, 0]

def U_tE6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 3;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, -1; 0, 0, 0, 0, 0, 0, 2]


theorem host_w : Host 3 (Classification.Sufficiency7.G7 *ᵥ x_w) PE :=
  ⟨N_w, M_w, c_w, by decide +kernel, by decide +kernel, C_w, D_w, by decide +kernel⟩
theorem host_y : Host 3 (Classification.Sufficiency7.G7 *ᵥ x_y) PE :=
  ⟨N_y, M_y, c_y, by decide +kernel, by decide +kernel, C_y, D_y, by decide +kernel⟩
theorem host_a1d5 : Host 3 (Classification.Sufficiency7.G7 *ᵥ x_a1d5) P3 :=
  ⟨N_a1d5, M_a1d5, c_a1d5, by decide +kernel, by decide +kernel, Psi_a1d5, E_a1d5,
      by decide +kernel⟩
theorem host_a6 : Host 3 (Classification.Sufficiency7.G7 *ᵥ x_a6) P3 :=
  ⟨N_a6, M_a6, c_a6, by decide +kernel, by decide +kernel, Psi_a6, E_a6, by decide +kernel⟩
theorem host_d6 : Host 3 (Classification.Sufficiency7.G7 *ᵥ x_d6) P3 :=
  ⟨N_d6, M_d6, c_d6, by decide +kernel, by decide +kernel, Psi_d6, E_d6, by decide +kernel⟩
theorem host_tA7 : Host 2 f_tA7 P2 :=
  ⟨N_tA7, M_tA7, c_tA7, by decide +kernel, by decide +kernel, Psi_tA7, U_tA7, by decide +kernel⟩
theorem host_tE6 : Host 2 f_tE6 P2 :=
  ⟨N_tE6, M_tE6, c_tE6, by decide +kernel, by decide +kernel, Psi_tE6, U_tE6, by decide +kernel⟩

end KimKimOh.Classification.Sufficiency6
