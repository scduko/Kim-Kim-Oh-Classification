import KimKimOh.Classification.Sufficiency8.Nine
import KimKimOh.Genus.E8A2.ClassOne
import KimKimOh.Local.Hensel

/-!
# The hard case of `n = 8`: `u^⊥` is represented by `E₈ ⊥ A₂`

`HardRep`: if `u ∈ ℤ⁹` is odd with exactly one entry prime to 3 and orthogonal to the columns of
`XC : ℤ^{9×8}`, whose Gram matrix is nondegenerate, then `E₈ ⊥ A₂`, hence `E₈ ⊥ I₃`, represents
`XCᵀ XC`. The Gram matrix is represented by `E₈ ⊥ A₂` over every `ℤ_p`, and `E₈ ⊥ A₂` has class
number one (`E8A2.localGlobal`). Locally, `XCᵀ XC = XCᵀ T XC` for `T = I₉` or `T = I₉ + uuᵀ`
(`u ⊥ XC`), and `E₈ ⊥ A₂` represents `T`:

* `p ≥ 5`: `T = I₉`, from a seed modulo `p` in the sublattice `PHᵀ g PH = diag(4⁸, 2, 6)`
  (`seed_odd`), with `2x² + 6y² = 1` solvable modulo `p` (`rank2_represents`, by counting squares);
* `p = 3`: `T = I₉ + uuᵀ ≡ diag(1, …, 2, …, 1)`, a seed in the same sublattice (`seed_three`);
* `p = 2`: `T = I₉ + uuᵀ`, which is `I₉ + J₉` up to signs modulo 4 off the diagonal and modulo 8
  on it; an integer seed `X2` (found by `scripts/classification/oh8/seed2.py`) and the dyadic
  Hensel lemma.

The map `A₂ → I₃`, `(a, b) ↦ (a, b − a, −b)`, then gives `E₈ ⊥ I₃ ⊂ E₈ ⊥ I₆` (`hardRepresents`),
which completes the argument for sublattices of `I₁₁` of rank 8 (`represents_I11`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency8

open Local Local.OddPrime E8A2 KimOh9

/-! ### `2x² + 6y² = 1` modulo `p ≥ 5` -/

theorem card_image_sq {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    p ≤ 2 * (Finset.univ.image fun x : ZMod p => b + a * x ^ 2).card := by
  classical
  have h := Finset.card_le_mul_card_image (f := fun x : ZMod p => b + a * x ^ 2)
    (Finset.univ : Finset (ZMod p)) 2
    (fun z hz => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      calc (Finset.univ.filter fun x' => b + a * x' ^ 2 = b + a * x ^ 2).card
          ≤ ({x, -x} : Finset (ZMod p)).card := Finset.card_le_card fun x' hx' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
            have : x' ^ 2 = x ^ 2 := by
              have := add_left_cancel hx'
              exact mul_left_cancel₀ ha this
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h <;> simp [h]
        _ ≤ 2 := Finset.card_le_two)
  rwa [Finset.card_univ, ZMod.card] at h

/-- **`2x² + 6y² = 1` modulo a prime `p ≥ 5`**, by counting: both `2x²` and `1 − 6y²` take
`(p + 1)/2` values. -/
theorem rank2_represents (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ∃ x y : ZMod p, 2 * x ^ 2 + 6 * y ^ 2 = 1 := by
  classical
  have hp := (Fact.out : p.Prime)
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h')
    have := hp.two_le
    omega
  have h6z : (-6 : ZMod p) ≠ 0 := by
    intro h
    have h6 : ((6 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    have hd := (ZMod.natCast_eq_zero_iff 6 p).mp h6
    have hle := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    interval_cases p <;> simp_all (config := { decide := true })
  have hA := card_image_sq h2z 0
  have hB := card_image_sq h6z 1
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  by_contra hne
  push Not at hne
  have hdisj : Disjoint (Finset.univ.image fun x : ZMod p => 0 + 2 * x ^ 2)
      (Finset.univ.image fun y : ZMod p => 1 + -6 * y ^ 2) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, hy⟩ := hz'
    exact hne x y (by linear_combination -hy)
  have hU := Finset.card_union_of_disjoint hdisj
  have hle : (Finset.univ.image fun x : ZMod p => 0 + 2 * x ^ 2) ∪
      (Finset.univ.image fun y : ZMod p => 1 + -6 * y ^ 2) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.card_le_card hle
  rw [Finset.card_univ, ZMod.card] at this
  omega

/-! ### The sublattice `diag(4⁸, 2, 6)` and the seeds at odd primes -/

/-- `PH`: the columns of `P8` (spanning `2D₈`-like vectors of norm 4 in `E₈`) and `(1, 0)`, `(1, 2)`
in `A₂`. -/
def PH : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 4, 0, 0; 1, 1, 1, 1, 1, 1, 1, 5, 0, 0; -1, 1, 1, 1, 1, 1, 1, 7, 0, 0;
    0, 0, 2, 2, 2, 2, 2, 10, 0, 0; 0, 0, 0, 2, 2, 2, 2, 8, 0, 0; 0, 0, 0, 0, 2, 2, 2, 6, 0, 0;
    0, 0, 0, 0, 0, 2, 2, 4, 0, 0; 0, 0, 0, 0, 0, 0, 2, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

/-- `diag(4⁸, 2, 6)`. -/
def dH : Fin 10 → ℤ := ![4, 4, 4, 4, 4, 4, 4, 4, 2, 6]

theorem PH_gram : PHᵀ * gE8A2 * PH = diagonal dH := by decide +kernel

theorem seed_host {p : ℕ} {T : Matrix (Fin 9) (Fin 9) (ZMod p)}
    (h : Seed ((diagonal dH).map (Int.castRingHom (ZMod p))) T) :
    Seed (gE8A2.map (Int.castRingHom (ZMod p))) T :=
  Seed.of_host (PH.map (Int.castRingHom (ZMod p)))
    (by rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, PH_gram]) h

/-- **The seed at `p ≥ 5`**: `I₉` in `diag(4⁸, 2, 6)`: `eᵢ/2` and `x e₈ + y e₉` with
`2x² + 6y² = 1`. -/
theorem seed_odd (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    Seed (gE8A2.map (Int.castRingHom (ZMod p)))
    ((1 : Matrix (Fin 9) (Fin 9) ℤ).map (Int.castRingHom (ZMod p))) := by
  obtain ⟨x, y, hxy⟩ := rank2_represents p h2 h3
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h')
    have := (Fact.out : p.Prime).two_le
    omega
  have h4 : (2 : ZMod p)⁻¹ ^ 2 * 4 = 1 := by
    field_simp
    norm_num
  apply seed_host
  obtain ⟨X1, hX1⟩ : ∃ X1 : Matrix (Fin 10) (Fin 9) (ZMod p),
      X1 = Matrix.of fun (r : Fin 10) (j : Fin 9) =>
      if j.val < 8 then (if r.val = j.val then (2 : ZMod p)⁻¹ else 0) else
          (if r.val = 8 then x else if r.val = 9 then y else 0) :=
    ⟨_, rfl⟩
  have key : X1ᵀ * (diagonal dH).map (Int.castRingHom (ZMod p)) * X1 =
      (1 : Matrix (Fin 9) (Fin 9) ℤ).map (Int.castRingHom (ZMod p)) := by
    rw [hX1]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
        diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, dH] <;>
      first | linear_combination h4 | linear_combination hxy
  exact ⟨X1, X1ᵀ, key, by rw [key, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- `diag(…, 2, …)` with `2` at `c`, modulo 3. -/
def D3 (c : Fin 9) : Matrix (Fin 9) (Fin 9) (ZMod 3) := diagonal fun j => if j = c then 2 else 1

/-- The seed at 3: `e₈` (norm 2) at `c`, and `eᵢ` (norm `4 ≡ 1`) elsewhere. -/
def X3 (c : Fin 9) : Matrix (Fin 10) (Fin 9) (ZMod 3) :=
  Matrix.of fun (r : Fin 10) (j : Fin 9) => if j = c then (if r.val = 8 then 1 else 0)
    else (if r.val = (if j < c then j.val else j.val - 1) then 1 else 0)

/-- `diag(4⁸, 2, 6)` modulo 3. -/
def d3 : Matrix (Fin 10) (Fin 10) (ZMod 3) := diagonal ![1, 1, 1, 1, 1, 1, 1, 1, 2, 0]

theorem dH3 : (diagonal dH).map (Int.castRingHom (ZMod 3)) = d3 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem X3_check : ∀ c : Fin 9, (X3 c)ᵀ * d3 * X3 c = D3 c ∧ D3 c * (X3 c)ᵀ * d3 * X3 c = 1 := by
  decide +kernel

theorem seed_three (c : Fin 9) : Seed (gE8A2.map (Int.castRingHom (ZMod 3))) (D3 c) := by
  apply seed_host
  rw [dH3]
  exact ⟨X3 c, D3 c * (X3 c)ᵀ, (X3_check c).1, (X3_check c).2⟩

theorem zmod3_sq {x : ZMod 3} (hx : x ≠ 0) : x ^ 2 = 1 := by
  revert x; decide

/-- **`p = 3`**: `E₈ ⊥ A₂` represents `I₉ + uuᵀ` when exactly the entry `c` of `u` is prime to 3. -/
theorem locallyRepresents_three (u : Fin 9 → ℤ) (c : Fin 9) (hc : ¬ 3 ∣ u c)
    (h0 : ∀ j, j ≠ c → 3 ∣ u j) :
    LocallyRepresents gE8A2 (1 + vecMulVec u u) 3 := by
  refine locallyRepresents_of_seed (by norm_num) gE8A2_transpose ?_ ?_
  · ext i j; simp [vecMulVec, Matrix.one_apply, eq_comm, mul_comm]
  have hz : ∀ j, j ≠ c → ((u j : ℤ) : ZMod 3) = 0 := fun j hj =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h0 j hj)
  have hcz : ((u c : ℤ) : ZMod 3) ≠ 0 := fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
  have e : (1 + vecMulVec u u).map (Int.castRingHom (ZMod 3)) = D3 c := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, D3,
      diagonal_apply,
      eq_intCast, Int.cast_add, Int.cast_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hic : i = c
      · subst hic; simp [← sq, zmod3_sq hcz]; rfl
      · simp [hic, hz i hic]
    · by_cases hic : i = c
      · subst hic; simp [hij, hz j (Ne.symm hij)]
      · simp [hij, hz i hic]
  rw [e]; exact seed_three c

/-! ### `p = 2` -/

/-- The dyadic seed (found by `scripts/classification/oh8/seed2.py`): `X2ᵀ g X2 ≡ I₉ + J₉`
modulo 4, and modulo 8 on the diagonal. -/
def X2 : Matrix (Fin 10) (Fin 9) ℤ :=
  !![1, 0, 1, -1, -1, 2, -2, 0, 2; 1, 0, 0, 2, 0, 0, -2, -1, 3; 1, -2, 0, 2, -2, 3, -1, -1, 3;
      1, -3, -2, 3, -2, 3, -2, 0, 5; 3, -2, -1, 2, -2, 2, -2, 0, 4; 2, -1, 0, 2, -2, 1, -2, 1, 4;
      2, -1, 0, 1, -3, 0, -2, 2, 1; 1, 0, 0, 0, -1, 0, -1, 1, 0; -1, 1, -1, 0, 0, 1, -1, 0, 1;
      -1, 1, 0, 0, 1, 0, 0, -1, 1]

/-- `X2ᵀ g C2 ≡ 1 (mod 2)`. -/
def C2 : Matrix (Fin 10) (Fin 9) ℤ :=
  !![1, 0, 1, 1, 1, 0, 0, 0, 0; 0, 1, 0, 0, 1, 0, 0, 0, 0; 0, 1, 0, 0, 1, 1, 1, 0, 0;
      0, 0, 0, 1, 1, 1, 0, 1, 0; 0, 1, 0, 1, 1, 1, 1, 1, 1; 0, 1, 1, 1, 0, 0, 1, 1, 0;
      1, 0, 1, 0, 0, 1, 1, 1, 0; 0, 1, 1, 1, 0, 1, 0, 0, 1; 1, 1, 1, 0, 0, 1, 1, 0, 1;
      0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem X2_check : (∀ i j : Fin 9, i ≠ j → 4 ∣ (X2ᵀ * gE8A2 * X2) i j - 1) ∧
    (∀ i : Fin 9, 8 ∣ (X2ᵀ * gE8A2 * X2) i i - 2) ∧
    (∀ i j : Fin 9, 2 ∣ (X2ᵀ * gE8A2 * C2) i j - (1 : Matrix (Fin 9) (Fin 9) ℤ) i j) := by
  decide +kernel

theorem odd_sq_mod8 {x : ℤ} (hx : ¬ 2 ∣ x) : 8 ∣ x ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  have : 2 ∣ k * (k + 1) := by
    rcases Int.even_mul_succ_self k with ⟨m, hm⟩; exact ⟨m, by rw [hm]; ring⟩
  obtain ⟨m, hm⟩ := this
  exact ⟨m, by linear_combination 4 * hm⟩

/-- The sign `±1 ≡ x (mod 4)` of an odd `x`. -/
def sign4 (x : ℤ) : ℤ := if x % 4 = 1 then 1 else -1

theorem sign4_mod (x : ℤ) (hx : ¬ 2 ∣ x) : 4 ∣ x - sign4 x := by unfold sign4; split_ifs <;> omega

theorem sign4_sq (x : ℤ) : sign4 x * sign4 x = 1 := by unfold sign4; split_ifs <;> norm_num

/-- **`p = 2`**: `E₈ ⊥ A₂` represents `I₉ + uuᵀ` for `u` odd. -/
theorem locallyRepresents_two (u : Fin 9 → ℤ) (hu : ∀ a, ¬ 2 ∣ u a) :
    LocallyRepresents gE8A2 (1 + vecMulVec u u) 2 := by
  set S : Matrix (Fin 9) (Fin 9) ℤ := diagonal fun a => sign4 (u a) with hS
  have hF : ∀ i j, ((X2 * S)ᵀ * gE8A2 * (X2 * S)) i j =
      sign4 (u i) * sign4 (u j) * (X2ᵀ * gE8A2 * X2) i j := by
    intro i j
    rw [show (X2 * S)ᵀ * gE8A2 * (X2 * S) = S * (X2ᵀ * gE8A2 * X2) * S by
      rw [transpose_mul, hS, diagonal_transpose]; simp only [Matrix.mul_assoc]]
    rw [hS, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  have hC : ∀ i j, ((X2 * S)ᵀ * gE8A2 * (C2 * S)) i j =
      sign4 (u i) * sign4 (u j) * (X2ᵀ * gE8A2 * C2) i j := by
    intro i j
    rw [show (X2 * S)ᵀ * gE8A2 * (C2 * S) = S * (X2ᵀ * gE8A2 * C2) * S by
      rw [transpose_mul, hS, diagonal_transpose]; simp only [Matrix.mul_assoc]]
    rw [hS, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  obtain ⟨hoff, hdiag, hC2⟩ := X2_check
  have h8 : ∀ i, 8 ∣ ((X2 * S)ᵀ * gE8A2 * (X2 * S)) i i - (1 + vecMulVec u u) i i := by
    intro i
    rw [hF, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply_eq]
    have h1 := hdiag i; have h2 := odd_sq_mod8 (hu i); have h3 := sign4_sq (u i)
    have e : sign4 (u i) * sign4 (u i) * (X2ᵀ * gE8A2 * X2) i i - (1 + u i * u i) =
        ((X2ᵀ * gE8A2 * X2) i i - 2) - (u i ^ 2 - 1) +
          (sign4 (u i) * sign4 (u i) - 1) * (X2ᵀ * gE8A2 * X2) i i := by
      ring
    rw [e, h3, sub_self, zero_mul, add_zero]
    exact dvd_sub h1 h2
  refine hensel_two gE8A2 gE8A2_transpose _ ?_ (X2 * S) (C2 * S) (fun i j => ?_) h8 (fun i j => ?_)
  · ext i j; simp [vecMulVec, Matrix.one_apply, eq_comm, mul_comm]
  · by_cases hij : i = j
    · subst hij; exact dvd_trans ⟨2, by norm_num⟩ (h8 i)
    rw [hF, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply_ne hij, zero_add]
    obtain ⟨k, hk⟩ := hoff i j hij
    obtain ⟨a, ha⟩ := sign4_mod (u i) (hu i)
    obtain ⟨b, hb⟩ := sign4_mod (u j) (hu j)
    exact ⟨sign4 (u i) * sign4 (u j) * k - (sign4 (u i) * b + a * sign4 (u j) + 4 * a * b), by
      linear_combination sign4 (u i) * sign4 (u j) * hk - u j * ha - (sign4 (u i) + 4 * a) * hb⟩
  · rw [hC]
    obtain ⟨k, hk⟩ := hC2 i j
    have si : 2 ∣ sign4 (u i) - 1 := by unfold sign4; split_ifs <;> norm_num
    have sj : 2 ∣ sign4 (u j) - 1 := by unfold sign4; split_ifs <;> norm_num
    obtain ⟨a, ha⟩ := si; obtain ⟨b, hb⟩ := sj
    exact ⟨(2 * a + 1) * (2 * b + 1) * k +
        (2 * a * b + a + b) * (1 : Matrix (Fin 9) (Fin 9) ℤ) i j, by
      rw [show sign4 (u i) = 2 * a + 1 by linarith, show sign4 (u j) = 2 * b + 1 by linarith]
      linear_combination (2 * a + 1) * (2 * b + 1) * hk⟩

/-! ### Assembly -/

/-- `E₈ ⊥ A₂ ⊂ E₈ ⊥ I₃`: the projection to `E₈`, and `A₂ → I₃`, `(a, b) ↦ (a, b − a, −b)`. -/
def EA : Matrix (Fin 8) (Fin 10) ℤ :=
  Matrix.of fun (a : Fin 8) (r : Fin 10) => if r.val = a.val then 1 else 0

/-- See `EA`. -/
def EB : Matrix (Fin 6) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, -1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem gE8A2_split : EAᵀ * G * EA + EBᵀ * EB = gE8A2 := by decide +kernel

/-- **The hard case.** -/
theorem hardRepresents : HardRep := by
  intro XC u hodd h1 hu hdet
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
  have hc3 : ¬ 3 ∣ u c := by
    have := Finset.mem_singleton_self c; rw [← hc] at this; simpa using this
  have h0 : ∀ j, j ≠ c → 3 ∣ u j := by
    intro j hj; by_contra h
    have : j ∈ Finset.univ.filter fun a => ¬ 3 ∣ u a := by simp [h]
    rw [hc] at this; exact hj (Finset.mem_singleton.mp this)
  have hV : vecMulVec u u * XC = 0 := by
    ext a k; simp [Matrix.mul_apply, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, hu k]
  have hT : XCᵀ * (1 + vecMulVec u u) * XC = XCᵀ * XC := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc XCᵀ, hV,
        Matrix.mul_zero, add_zero]
  have hB : ∀ y : Fin 8 → ℤ, XC *ᵥ y = 0 → y = 0 := fun y hy =>
    GramLattice.mulVec_eq_zero_of_det_ne_zero hdet y (by rw [← mulVec_mulVec, hy, mulVec_zero])
  have hpd := GramLattice.posDef_pullback_int (standardLattice 9) hB
  rw [show (standardLattice 9).gram = 1 from diagonal_one, Matrix.mul_one] at hpd
  have hloc : ∀ p : ℕ, p.Prime → LocallyRepresents gE8A2
      (⟨XCᵀ * XC, hpd⟩ : GramLattice (Fin 8)).gram p := by
    intro p hp
    have hfac : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p = 2
    · subst h2; exact (locallyRepresents_two u hodd).trans (locallyRepresents_of_eq XC hT 2)
    by_cases h3 : p = 3
    · subst h3; exact (locallyRepresents_three u c hc3 h0).trans (locallyRepresents_of_eq XC hT 3)
    exact (locallyRepresents_of_seed h2 gE8A2_transpose transpose_one (seed_odd p h2 h3)).trans
      (locallyRepresents_of_eq XC (by rw [Matrix.mul_one]) p)
  obtain ⟨H, hH⟩ := localGlobal ⟨XCᵀ * XC, hpd⟩ hloc
  refine ⟨EA * H, EB * H, ?_⟩
  calc (EA * H)ᵀ * G * (EA * H) + (EB * H)ᵀ * (EB * H) = Hᵀ * (EAᵀ * G * EA + EBᵀ * EB) * H := by
        simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = XCᵀ * XC := by rw [gE8A2_split]; exact hH

/-- **Rank 8.** Every sublattice of `I₁₁` of rank 8 is represented by `E₈ ⊥ I₈`. -/
theorem represents_I11 (X : Matrix (Fin 11) (Fin 8) ℤ) :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℤ, Aᵀ * G * A + Bᵀ * B = Xᵀ * X :=
  rep_I11_of_hard hardRepresents X

end KimKimOh.Classification.Sufficiency8
