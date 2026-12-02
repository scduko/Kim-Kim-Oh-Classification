import KimKimOh.Genus.TwoAdic

/-!
# `p`-adic normal forms of ternaries at an odd prime

For an odd prime `p` and an integer `ε` that is not a square modulo `p`, every ternary integer
matrix of nonzero determinant is represented over `ℤ_p` by a diagonal form `⟨c₀, c₁, c₂⟩` with
`cᵢ ∈ {1, ε, p, p ε}` (`rank3P`). Hence a host representing these 64 forms exactly represents
every ternary over `ℤ_p` (`rank3_odd_of_table`).

The proof splits off a unit diagonal entry by a change of basis of determinant prime to `p`
(creating one by `e₀ ↦ e₀ + e₁` when the diagonal vanishes modulo `p`), classifies units by their
square class (Hensel's lemma from a seed modulo `p`), and divides a form `≡ 0 (mod p)` by `p`.
-/

open Matrix

namespace KimKimOh.OddNormalForm

open Local LocalRank2 LocalRank3 TwoAdic Local.OddPrime

/-- The unary normal forms at `p`. -/
def Up (p : ℕ) (ε : ℤ) : List ℤ := [1, ε, p, p * ε]

/-- Scaling a local representation. -/
theorem LocallyRepresents.smul {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℤ}
    {B : Matrix κ κ ℤ} {p : ℕ} (n : ℤ) (h : LocallyRepresents A B p) :
    LocallyRepresents (n • A) (n • B) p := by
  intro k
  obtain ⟨X, hX⟩ := h k
  refine ⟨X, fun i j => ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul,
    ← mul_sub]
  exact dvd_mul_of_dvd_right (hX i j) n

variable {p : ℕ} [hp : Fact p.Prime]

/-- A unit `t ≡ c u²` is represented by `⟨c⟩` over `ℤ_p` (Hensel's lemma). -/
theorem unit_represents (hp2 : p ≠ 2) {c t u : ℤ} (hc : ¬ (p : ℤ) ∣ c) (hu : ¬ (p : ℤ) ∣ u)
    (h : (p : ℤ) ∣ t - c * u ^ 2) : LocallyRepresents !![c] !![t] p := by
  refine locallyRepresents_of_seed hp2 (by ext i j; fin_cases i; fin_cases j; rfl)
    (by ext i j; fin_cases i; fin_cases j; rfl)
    ⟨!![(u : ZMod p)], !![((c * u : ℤ) : ZMod p)⁻¹], ?_, ?_⟩
  · have ht : (t : ZMod p) = c * u ^ 2 := by
      rw [← sub_eq_zero]; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ht]; ring
  · have hc' := intCast_ne_zero_of_not_dvd hc
    have hu' := intCast_ne_zero_of_not_dvd hu
    ext i j; fin_cases i; fin_cases j; simp
        [Matrix.mul_apply, Matrix.vecMul, dotProduct]; field_simp

/-- **The unary normal forms at `p`.** -/
theorem unaryP (hp2 : p ≠ 2) {ε : ℤ} (hεp : ¬ (p : ℤ) ∣ ε) (hε : ¬ IsSquare ((ε : ℤ) : ZMod p)) :
    ∀ (n : ℕ) (t : ℤ), t.natAbs = n → t ≠ 0 → ∃ c ∈ Up p ε, LocallyRepresents !![c] !![t] p := by
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h =>
    hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn ht
  by_cases hpt : (p : ℤ) ∣ t
  · obtain ⟨t₁, rfl⟩ := hpt
    have ht₁ : t₁ ≠ 0 := by rintro rfl; simp at ht
    have hlt : t₁.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have := Int.natAbs_pos.mpr ht₁
      have := hp.out.two_le
      nlinarith
    obtain ⟨c₁, hc₁, h₁⟩ := ih _ hlt t₁ rfl ht₁
    have h₂ : LocallyRepresents !![(p : ℤ) * c₁] !![(p : ℤ) * t₁] p := by
      have := LocallyRepresents.smul (p : ℤ) h₁
      rwa [show (p : ℤ) • !![c₁] = !![(p : ℤ) * c₁] by ext i j; fin_cases i; fin_cases j; simp,
        show (p : ℤ) • !![t₁] = !![(p : ℤ) * t₁] by ext i j; fin_cases i; fin_cases j; simp] at this
    have hq (u : ℤ) : LocallyRepresents !![u] !![(p : ℤ) * ((p : ℤ) * u)] p :=
      locallyRepresents_of_eq !![(p : ℤ)]
          (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring) p
    simp only [Up, List.mem_cons, List.not_mem_nil, or_false] at hc₁
    rcases hc₁ with h | h | h | h <;> rw [h] at h₂
    · exact ⟨p, by simp [Up], by simpa using h₂⟩
    · exact ⟨p * ε, by simp [Up], h₂⟩
    · exact ⟨1, by simp [Up],
        (by simpa using hq 1 : LocallyRepresents !![1] !![(p : ℤ) * p] p).trans h₂⟩
    · exact ⟨ε, by simp [Up], (hq ε).trans h₂⟩
  · rcases isSquare_or_isSquare hp2 hpt hp1 (by simpa using hε) with h | h
    · obtain ⟨u, hu, hdiv⟩ := exists_sq_class hpt hp1 h
      exact ⟨1, by simp [Up], unit_represents hp2 hp1 hu hdiv⟩
    · obtain ⟨u, hu, hdiv⟩ := exists_sq_class hpt hεp h
      exact ⟨ε, by simp [Up], unit_represents hp2 hεp hu hdiv⟩

omit hp in
/-- `p c` is represented exactly by a unary normal form, for `c` a unary normal form. -/
theorem doubleP {ε c : ℤ} (hc : c ∈ Up p ε) : ∃ c' ∈ Up p ε, ∃ x : ℤ, x * x * c' = p * c := by
  simp only [Up, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h <;> rw [h]
  · exact ⟨p, by simp [Up], 1, by ring⟩
  · exact ⟨p * ε, by simp [Up], 1, by ring⟩
  · exact ⟨1, by simp [Up], p, by ring⟩
  · exact ⟨ε, by simp [Up], p, by ring⟩

theorem natAbs_le_of_pow_dvd {N : ℕ} {d : ℤ} (hd : d ≠ 0) (h : (p : ℤ) ^ N ∣ d) : N <
    d.natAbs + 1 := by
  have h1 := Int.natAbs_le_of_dvd_ne_zero h hd
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 : N < p ^ N := Nat.lt_pow_self hp.out.one_lt
  omega

/-- **Splitting off a unit** from a binary. -/
theorem rank2_splitP (hp2 : p ≠ 2) {ε : ℤ} (hεp : ¬ (p : ℤ) ∣ ε)
    (hε : ¬ IsSquare ((ε : ℤ) : ZMod p))
    (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hdet : a * c - b * b ≠ 0) :
    ∃ c₁ ∈ Up p ε, ∃ c₂ ∈ Up p ε, LocallyRepresents (rank2 c₁ 0 c₂) (rank2 a b c) p := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  obtain ⟨c₁, hc₁, h₁⟩ := unaryP hp2 hεp hε _ a rfl ha0
  obtain ⟨c₂, hc₂, h₂⟩ := unaryP hp2 hεp hε _ (a * (a * c - b * b)) rfl (mul_ne_zero ha0 hdet)
  have hS : (!![1, -b; 0, a] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * rank2 a b c * !![1, -b; 0, a] =
      rank2 a 0 (a * (a * c - b * b)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
        [rank2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  exact ⟨c₁, hc₁, c₂, hc₂, (orthogonal11 h₁ h₂).trans
    (locallyRepresents_conj hp.out _ hS (by simpa [Matrix.det_fin_two] using ha))⟩

/-- **The binary normal forms at `p`.** -/
theorem rank2P (hp2 : p ≠ 2) {ε : ℤ} (hεp : ¬ (p : ℤ) ∣ ε) (hε : ¬ IsSquare ((ε : ℤ) : ZMod p)) :
    ∀ (N : ℕ) (a b c : ℤ), ¬ (p : ℤ) ^ N ∣ a * c - b * b →
      ∃ c₁ ∈ Up p ε, ∃ c₂ ∈ Up p ε, LocallyRepresents (rank2 c₁ 0 c₂) (rank2 a b c) p := by
  have hpZ := Nat.prime_iff_prime_int.mp hp.out
  have hp2Z : ¬ (p : ℤ) ∣ 2 := fun h => hp2 (by
    have := Int.le_of_dvd (by norm_num) h
    have := hp.out.two_le
    have h2 : (p : ℤ) = 2 := by omega
    exact_mod_cast h2)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b c hN
  have hdet : a * c - b * b ≠ 0 := fun h => hN (h ▸ dvd_zero _)
  by_cases ha : (p : ℤ) ∣ a
  swap
  · exact rank2_splitP hp2 hεp hε a b c ha hdet
  by_cases hc : (p : ℤ) ∣ c
  swap
  · obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := rank2_splitP hp2 hεp hε c b a hc (by rwa [mul_comm])
    exact ⟨c₁, hc₁, c₂, hc₂, h.trans (locallyRepresents_of_eq _ (swap_rank2 a b c) p)⟩
  by_cases hb : (p : ℤ) ∣ b
  swap
  · have ha' : ¬ (p : ℤ) ∣ a + 2 * b + c := fun h => by
      have : (p : ℤ) ∣ 2 * b := by
        have := dvd_sub (dvd_sub h ha) hc
        rwa [show a + 2 * b + c - a - c = 2 * b by ring] at this
      rcases hpZ.dvd_or_dvd this with h2 | h2
      exacts [hp2Z h2, hb h2]
    obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := rank2_splitP hp2 hεp hε (a + 2 * b + c) (b + c) c ha'
      (by intro h0; apply hdet; linear_combination h0)
    refine ⟨c₁, hc₁, c₂, hc₂, h.trans (locallyRepresents_of_eq !![1, 0; -1, 1] ?_ p)⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [rank2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  obtain ⟨a₁, rfl⟩ := ha
  obtain ⟨b₁, rfl⟩ := hb
  obtain ⟨c₁, rfl⟩ := hc
  have hdet' : (p : ℤ) * a₁ * ((p : ℤ) * c₁) - (p : ℤ) * b₁ * ((p : ℤ) * b₁) =
      (p : ℤ) ^ 2 * (a₁ * c₁ - b₁ * b₁) := by ring
  rw [hdet'] at hN
  have hN2 : 2 ≤ N := by
    by_contra hlt
    exact hN ((pow_dvd_pow (p : ℤ) (by omega : N ≤ 2)).mul_right _)
  have h' : ¬ (p : ℤ) ^ (N - 2) ∣ a₁ * c₁ - b₁ * b₁ := fun ⟨t, ht⟩ =>
    hN ⟨t, by rw [ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN2]⟩
  obtain ⟨d₁, hd₁, d₂, hd₂, h₁⟩ := ih (N - 2) (by omega) a₁ b₁ c₁ h'
  obtain ⟨e₁, he₁, x₁, hx₁⟩ := doubleP hd₁
  obtain ⟨e₂, he₂, x₂, hx₂⟩ := doubleP hd₂
  have hX : (!![x₁, 0; 0, x₂] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * rank2 e₁ 0 e₂ * !![x₁, 0; 0, x₂] =
      rank2 (p * d₁) 0 (p * d₂) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rank2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hx₁
    · linear_combination hx₂
  refine ⟨e₁, he₁, e₂, he₂, (locallyRepresents_of_eq _ hX p).trans ?_⟩
  have := LocallyRepresents.smul (p : ℤ) h₁
  rwa [show (p : ℤ) • rank2 d₁ 0 d₂ = rank2 (p * d₁) 0 (p * d₂)
    by ext i j; fin_cases i <;> fin_cases j <;> simp [rank2],
    show (p : ℤ) • rank2 a₁ b₁ c₁ = rank2 (p * a₁) (p * b₁) (p * c₁) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rank2]] at this

theorem rank2P' (hp2 : p ≠ 2) {ε : ℤ} (hεp : ¬ (p : ℤ) ∣ ε) (hε : ¬ IsSquare ((ε : ℤ) : ZMod p))
    (a b c : ℤ) (hdet : a * c - b * b ≠ 0) :
    ∃ c₁ ∈ Up p ε, ∃ c₂ ∈ Up p ε, LocallyRepresents (rank2 c₁ 0 c₂) (rank2 a b c) p :=
  rank2P hp2 hεp hε _ a b c fun h => (natAbs_le_of_pow_dvd hdet h).ne' rfl |>.elim

/-- **Splitting off a unit** from a ternary. -/
theorem rank3_splitP (hp2 : p ≠ 2) {ε : ℤ} (hεp : ¬ (p : ℤ) ∣ ε)
    (hε : ¬ IsSquare ((ε : ℤ) : ZMod p))
    (g : Form3) (ha : ¬ (p : ℤ) ∣ g.a) (hdet : g.det ≠ 0) :
    ∃ c₀ ∈ Up p ε, ∃ c₁ ∈ Up p ε, ∃ c₂ ∈ Up p ε,
      LocallyRepresents (rank3Matrix c₀ 0 c₁ 0 0 c₂) g.toMatrix p := by
  have ha0 : g.a ≠ 0 := by rintro h; exact ha (h ▸ dvd_zero _)
  set x' := g.a * (g.a * g.c - g.b * g.b)
  set y' := g.a * (g.a * g.e - g.b * g.d)
  set z' := g.a * (g.a * g.f - g.d * g.d)
  have hd' : x' * z' - y' * y' ≠ 0 := by
    have : x' * z' - y' * y' = g.a ^ 3 * g.det := by
      simp only [x', y', z', Form3.det, Form3.delta]; ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 3 ha0) hdet
  obtain ⟨c₁, hc₁, c₂, hc₂, hB⟩ := rank2P' hp2 hεp hε x' y' z' hd'
  obtain ⟨c₀, hc₀, h₀⟩ := unaryP hp2 hεp hε _ g.a rfl ha0
  have hS : (!![1, -g.b, -g.d; 0, g.a, 0; 0, 0, g.a] : Matrix (Fin 3) (Fin 3) ℤ)ᵀ * g.toMatrix *
      !![1, -g.b, -g.d; 0, g.a, 0; 0, 0, g.a] = rank3Matrix g.a 0 x' 0 y' z' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Form3.toMatrix, rank3Matrix, x', y', z', Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hconj := locallyRepresents_conj hp.out _ hS (by
    have : (!![1, -g.b, -g.d; 0, g.a, 0; 0, 0, g.a] : Matrix (Fin 3) (Fin 3) ℤ).det =
        g.a * g.a := by
      simp [Matrix.det_fin_three]
    rw [this]
    intro h
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h with h | h <;> exact ha h)
  exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, (orthogonal12 h₀ hB).trans hconj⟩

/-- `e₀ ↦ e₀ + e₁`. -/
def shear01 (g : Form3) : Form3 := ⟨g.a + 2 * g.b + g.c, g.b + g.c, g.c, g.d + g.e, g.e, g.f⟩

theorem shear01_represents (g : Form3) (p : ℕ) :
    LocallyRepresents (shear01 g).toMatrix g.toMatrix p :=
  locallyRepresents_of_eq !![1, 0, 0; -1, 1, 0; 0, 0, 1] (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [shear01, Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring) p

theorem shear01_det (g : Form3) : (shear01 g).det = g.det := by
  simp [shear01, Form3.det, Form3.delta]; ring

/-- **The ternary normal forms at `p`.** -/
theorem rank3P (hp2 : p ≠ 2) {ε : ℤ} (hεp : ¬ (p : ℤ) ∣ ε) (hε : ¬ IsSquare ((ε : ℤ) : ZMod p)) :
    ∀ (N : ℕ) (g : Form3), ¬ (p : ℤ) ^ N ∣ g.det →
      ∃ c₀ ∈ Up p ε, ∃ c₁ ∈ Up p ε, ∃ c₂ ∈ Up p ε,
        LocallyRepresents (rank3Matrix c₀ 0 c₁ 0 0 c₂) g.toMatrix p := by
  have hpZ := Nat.prime_iff_prime_int.mp hp.out
  have hp2Z : ¬ (p : ℤ) ∣ 2 := fun h => hp2 (by
    have := Int.le_of_dvd (by norm_num) h
    have := hp.out.two_le
    have h2 : (p : ℤ) = 2 := by omega
    exact_mod_cast h2)
  -- a unit off-diagonal entry `b` with `p ∣ a`, `p ∣ c`
  have hshear : ∀ g : Form3, (p : ℤ) ∣ g.a → (p : ℤ) ∣ g.c → ¬ (p : ℤ) ∣ g.b → g.det ≠ 0 →
      ∃ c₀ ∈ Up p ε, ∃ c₁ ∈ Up p ε, ∃ c₂ ∈ Up p ε,
        LocallyRepresents (rank3Matrix c₀ 0 c₁ 0 0 c₂) g.toMatrix p := by
    intro g ha hc hb hdet
    have ha' : ¬ (p : ℤ) ∣ (shear01 g).a := fun h => by
      have : (p : ℤ) ∣ 2 * g.b := by
        have := dvd_sub (dvd_sub h ha) hc
        rwa [show (shear01 g).a - g.a - g.c = 2 * g.b by simp [shear01]; ring] at this
      rcases hpZ.dvd_or_dvd this with h2 | h2
      exacts [hp2Z h2, hb h2]
    obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h⟩ :=
        rank3_splitP hp2 hεp hε (shear01 g) ha' (by rwa [shear01_det])
    exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h.trans (shear01_represents g p)⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN
  have hdet : g.det ≠ 0 := fun h => hN (h ▸ dvd_zero _)
  by_cases ha : (p : ℤ) ∣ g.a
  swap
  · exact rank3_splitP hp2 hεp hε g ha hdet
  by_cases hc : (p : ℤ) ∣ g.c
  swap
  · obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h⟩ :=
      rank3_splitP hp2 hεp hε (swap01 g) hc (by rwa [swap01_det])
    exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h.trans (swap01_represents g p)⟩
  by_cases hf : (p : ℤ) ∣ g.f
  swap
  · obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h⟩ :=
      rank3_splitP hp2 hεp hε (swap02 g) hf (by rwa [swap02_det])
    exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h.trans (swap02_represents g p)⟩
  by_cases hb : (p : ℤ) ∣ g.b
  swap
  · exact hshear g ha hc hb hdet
  by_cases hd : (p : ℤ) ∣ g.d
  swap
  · obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h⟩ := hshear (swap12 g) ha hf hd (by rwa [swap12_det])
    exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h.trans (swap12_represents g p)⟩
  by_cases he : (p : ℤ) ∣ g.e
  swap
  · obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h⟩ := hshear (swap02 g) hf hc he (by rwa [swap02_det])
    exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h.trans (swap02_represents g p)⟩
  obtain ⟨a₁, ha₁⟩ := ha
  obtain ⟨b₁, hb₁⟩ := hb
  obtain ⟨c₁, hc₁⟩ := hc
  obtain ⟨d₁, hd₁⟩ := hd
  obtain ⟨e₁, he₁⟩ := he
  obtain ⟨f₁, hf₁⟩ := hf
  set g₁ : Form3 := ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩
  have hg : g.toMatrix = (p : ℤ) • g₁.toMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Form3.toMatrix, g₁, ha₁, hb₁, hc₁, hd₁, he₁, hf₁]
  have hdet' : g.det = (p : ℤ) ^ 3 * g₁.det := by
    simp only [Form3.det, Form3.delta, g₁, ha₁, hb₁, hc₁, hd₁, he₁, hf₁]; ring
  rw [hdet'] at hN
  have hN3 : 3 ≤ N := by
    by_contra hlt
    exact hN ((pow_dvd_pow (p : ℤ) (by omega : N ≤ 3)).mul_right _)
  have h' : ¬ (p : ℤ) ^ (N - 3) ∣ g₁.det := fun ⟨t, ht⟩ =>
    hN ⟨t, by rw [ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hN3]⟩
  obtain ⟨k₀, hk₀, k₁, hk₁, k₂, hk₂, h₁⟩ := ih (N - 3) (by omega) g₁ h'
  obtain ⟨m₀, hm₀, x₀, hx₀⟩ := doubleP hk₀
  obtain ⟨m₁, hm₁, x₁, hx₁⟩ := doubleP hk₁
  obtain ⟨m₂, hm₂, x₂, hx₂⟩ := doubleP hk₂
  have hX : (!![x₀, 0, 0; 0, x₁, 0; 0, 0, x₂] : Matrix (Fin 3) (Fin 3) ℤ)ᵀ *
      rank3Matrix m₀ 0 m₁ 0 0 m₂ *
      !![x₀, 0, 0; 0, x₁, 0; 0, 0, x₂] = (p : ℤ) • rank3Matrix k₀ 0 k₁ 0 0 k₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
        [rank3Matrix, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hx₀
    · linear_combination hx₁
    · linear_combination hx₂
  refine ⟨m₀, hm₀, m₁, hm₁, m₂, hm₂, (locallyRepresents_of_eq _ hX p).trans ?_⟩
  rw [hg]
  exact LocallyRepresents.smul (p : ℤ) h₁

/-- **Ternaries at an odd prime from the normal forms.** A senary host `G` representing exactly
each `⟨c₀, c₁, c₂⟩`, `cᵢ ∈ {1, ε, p, p ε}` (`w` lists the witnesses, indexed `16 i + 4 j + k`),
represents every ternary of nonzero determinant over `ℤ_p`. -/
theorem rank3_odd_of_table (hp2 : p ≠ 2) {ε : ℤ} (hεp : ¬ (p : ℤ) ∣ ε)
    (hε : ¬ IsSquare ((ε : ℤ) : ZMod p)) (G : Matrix (Fin 6) (Fin 6) ℤ) (w : List (List ℤ))
    (hw : ∀ i : ℕ, i < 4 → ∀ j : ℕ, j < 4 → ∀ k : ℕ, k < 4 →
      (matrix63 (w.getD (16 * i + 4 * j + k) []))ᵀ * G * matrix63 (w.getD (16 * i + 4 * j + k) []) =
        rank3Matrix ((Up p ε).getD i 0) 0 ((Up p ε).getD j 0) 0 0 ((Up p ε).getD k 0))
    (g : Form3) (hg : g.det ≠ 0) : LocallyRepresents G g.toMatrix p := by
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h⟩ := rank3P hp2 hεp hε _ g fun h =>
    (natAbs_le_of_pow_dvd hg h).ne' rfl |>.elim
  obtain ⟨i, hi, rfl⟩ := exists_getD 0 hc₀
  obtain ⟨j, hj, rfl⟩ := exists_getD 0 hc₁
  obtain ⟨k, hk, rfl⟩ := exists_getD 0 hc₂
  have h4 : (Up p ε).length = 4 := rfl
  exact (locallyRepresents_of_eq _ (hw i (h4 ▸ hi) j (h4 ▸ hj) k (h4 ▸ hk)) p).trans h

end KimKimOh.OddNormalForm
