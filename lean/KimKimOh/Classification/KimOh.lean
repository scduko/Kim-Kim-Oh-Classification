import KimKimOh.Classification.Orth
import KimKimOh.Roots
import Mathlib.Data.Finset.Sort

/-!
# Complements of roots in `I₉` (KKO, proof of Proposition 3)

Kim–Oh: every lattice of rank 6 with even determinant is represented by `I₉`. KKO derive:

* `represents_compl_A1`: if `I₉` represents `ℓ ⊥ A₁`, then `I₇ ⊥ ⟨2⟩` represents `ℓ`: the root is
  `±e_a ± e_b`, and the vectors orthogonal to it have `w_b = ±w_a`.
* `represents_compl_A1A2`: if `I₉` represents `ℓ ⊥ A₁ ⊥ A₂`, then `I₄ ⊥ ⟨2⟩ ⊥ ⟨3⟩` represents `ℓ`:
  the two roots of `A₂` share exactly one coordinate `c`, the root of `A₁` avoids their three
  coordinates, and the vectors orthogonal to all three are determined on these five coordinates by
  two of them.
-/

namespace KimKimOh

open Matrix GramLattice

/-- A sum over `Fin n` splits over a finset and the enumeration of its complement. -/
theorem sum_split_compl {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℤ) :
    ∑ i, f i = ∑ i ∈ S, f i + ∑ j : Fin Sᶜ.card, f (Sᶜ.orderIsoOfFin rfl j) := by
  rw [← Finset.sum_add_sum_compl S f]
  congr 1
  rw [← Finset.sum_coe_sort Sᶜ]
  exact ((Sᶜ.orderIsoOfFin rfl).toEquiv.sum_comp (fun x => f x)).symm

/-- The entries of a root. -/
theorem root_entries {n : ℕ} {u : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (h0 : ∀ l, l ≠ i → l ≠ j → u l = 0) :
    ∀ w : Fin n → ℤ, ∑ l, u l * w l = u i * w i + u j * w j := by
  intro w
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), Finset.sum_eq_zero]
  · ring
  · intro l hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    rw [h0 l hl.2 hl.1, zero_mul]

theorem sq_pm {s : ℤ} (h : s = 1 ∨ s = -1) : s * s = 1 := by rcases h with rfl | rfl <;> norm_num

/-- **The complement of a root in `I₉`.** -/
theorem represents_compl_A1 {k : ℕ} (ℓ : GramLattice (Fin k))
    (h : (standardLattice 9).Represents (orthogonalSumFin ℓ rootA1)) :
    (orthogonalSumFin (standardLattice 7) rootA1).Represents ℓ := by
  rw [← (isometric_orthogonalSumFin (standardLattice 7) rootA1).represents_iff,
      represents_orthogonalSum_iff]
  rw [represents_iff_vectors] at h
  obtain ⟨x, hx⟩ := h
  set r := x (finSumFinEquiv (Sum.inr 0))
  have hr : ∑ l, r l * r l = 2 := by
    have := hx (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inr 0))
    rw [standard_bilinearForm, orthogonalSumFin_gram_apply] at this
    rw [this]
    simp [rootA1, diagonalLattice]
  obtain ⟨a, b, hab, ha, hb, h0⟩ := root_support r hr
  have hre := root_entries hab h0
  -- the vectors of `ℓ`
  set w : Fin k → Fin 9 → ℤ := fun s => x (finSumFinEquiv (Sum.inl s))
  have hw : ∀ s, w s b = -(r a * r b) * w s a := by
    intro s
    have := hx (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inl s))
    rw [standard_bilinearForm, hre, orthogonalSumFin_gram_apply] at this
    simp only [orthogonalSum_gram, fromBlocks_apply₂₁, Matrix.zero_apply] at this
    have h1 := sq_pm hb
    linear_combination (r b) * this - (w s b) * h1
  set S : Finset (Fin 9) := {a, b}
  have hS : Sᶜ.card = 7 := by
    rw [Finset.card_compl, Finset.card_pair hab]
    rfl
  set τ := fun j : Fin 7 => ((Sᶜ.orderIsoOfFin rfl (Fin.cast hS.symm j) : Fin 9))
  refine ⟨fun s j => w s (τ j), fun s _ => w s a, fun s t => ?_⟩
  have hst := hx (finSumFinEquiv (Sum.inl s)) (finSumFinEquiv (Sum.inl t))
  rw [standard_bilinearForm, sum_split_compl S, orthogonalSumFin_gram_apply] at hst
  simp only [orthogonalSum_gram, fromBlocks_apply₁₁] at hst
  have hsum : ∑ i ∈ S, w s i * w t i = 2 * (w s a * w t a) := by
    rw [Finset.sum_pair hab, hw s, hw t]
    have ha2 := sq_pm ha
    have hb2 := sq_pm hb
    linear_combination (w s a * w t a) * (r b * r b) * ha2 + (w s a * w t a) * hb2
  have hcomp : ∑ j : Fin 7, w s (τ j) * w t (τ j) =
      ∑ j : Fin Sᶜ.card, w s (Sᶜ.orderIsoOfFin rfl j) * w t (Sᶜ.orderIsoOfFin rfl j) := by
    rw [← (finCongr hS.symm).sum_comp]
    rfl
  have hT : (standardLattice 7).bilinearForm (fun j => w s (τ j)) (fun j => w t (τ j)) +
      rootA1.bilinearForm (fun _ => w s a) (fun _ => w t a) =
      ∑ j : Fin 7, w s (τ j) * w t (τ j) + 2 * (w s a * w t a) := by
    rw [standard_bilinearForm]
    simp [rootA1, diagonalLattice, bilinearForm, mulVec, dotProduct]
    ring
  rw [hT, hcomp, ← hsum, add_comm]
  exact hst

/-- The supports of two roots with pairing `-1` share exactly one coordinate. -/
theorem a2_shape {n : ℕ} (r₁ r₂ : Fin n → ℤ) (h1 : ∑ l, r₁ l * r₁ l = 2) (h2 : ∑ l, r₂ l * r₂ l = 2)
    (h12 : ∑ l, r₁ l * r₂ l = -1) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (r₁ a = 1 ∨ r₁ a = -1) ∧ (r₁ c = 1 ∨ r₁ c = -1) ∧
      (r₂ b = 1 ∨ r₂ b = -1) ∧ (r₂ c = 1 ∨ r₂ c = -1) ∧ r₁ c * r₂ c = -1 ∧
      (∀ l, l ≠ a → l ≠ c → r₁ l = 0) ∧ (∀ l, l ≠ b → l ≠ c → r₂ l = 0) := by
  obtain ⟨i₁, j₁, hij₁, hi₁, hj₁, h0₁⟩ := root_support r₁ h1
  obtain ⟨i₂, j₂, hij₂, hi₂, hj₂, h0₂⟩ := root_support r₂ h2
  have e12 := root_entries hij₁ h0₁ r₂
  rw [e12] at h12
  have hsq : ∀ {u : ℤ}, (u = 1 ∨ u = -1) → u * u = 1 := fun h => sq_pm h
  have hvals : ∀ l, r₂ l = 0 ∨ r₂ l = 1 ∨ r₂ l = -1 := by
    intro l
    by_cases hl : l = i₂
    · subst hl; rcases hi₂ with h | h <;> simp [h]
    by_cases hl' : l = j₂
    · subst hl'; rcases hj₂ with h | h <;> simp [h]
    simp [h0₂ l hl hl']
  -- exactly one of `r₂ i₁`, `r₂ j₁` is nonzero
  have hone : (r₂ i₁ ≠ 0 ∧ r₂ j₁ = 0) ∨ (r₂ i₁ = 0 ∧ r₂ j₁ ≠ 0) := by
    rcases hvals i₁ with h | h | h <;> rcases hvals j₁ with h' | h' | h' <;>
      rcases hi₁ with g | g <;> rcases hj₁ with g' | g' <;> simp_all
  -- the other coordinate of `r₂`
  have hother : ∀ c, r₂ c ≠ 0 → ∃ b, b ≠ c ∧ (r₂ b = 1 ∨ r₂ b = -1) ∧
      ∀ l, l ≠ b → l ≠ c → r₂ l = 0 := by
    intro c hc
    by_cases hci : c = i₂
    · subst hci
      exact ⟨j₂, hij₂.symm, hj₂, fun l h h' => h0₂ l h' h⟩
    by_cases hcj : c = j₂
    · subst hcj
      exact ⟨i₂, hij₂, hi₂, fun l h h' => h0₂ l h h'⟩
    exact absurd (h0₂ c hci hcj) hc
  rcases hone with ⟨hn, hz⟩ | ⟨hz, hn⟩
  · obtain ⟨b, hbc, hb, h0b⟩ := hother i₁ hn
    have hba : b ≠ j₁ := fun h => by rw [h] at hb; rcases hb with g | g <;> simp_all
    refine ⟨j₁, b, i₁, hba.symm, hij₁.symm, hbc, hj₁, hi₁, hb, ?_, ?_,
      fun l h h' => h0₁ l h' h, h0b⟩
    · rcases hvals i₁ with g | g | g <;> simp_all
    · rw [hz, mul_zero, add_zero] at h12; exact h12
  · obtain ⟨b, hbc, hb, h0b⟩ := hother j₁ hn
    have hba : b ≠ i₁ := fun h => by rw [h] at hb; rcases hb with g | g <;> simp_all
    refine ⟨i₁, b, j₁, hba.symm, hij₁, hbc, hi₁, hj₁, hb, ?_, ?_, h0₁, h0b⟩
    · rcases hvals j₁ with g | g | g <;> simp_all
    · rw [hz, mul_zero, zero_add] at h12; exact h12

/-- **The complement of `A₁ ⊥ A₂` in `I₉`.** -/
theorem represents_compl_A1A2 {k : ℕ} (ℓ : GramLattice (Fin k))
    (h : (standardLattice 9).Represents (orthogonalSumFin ℓ (orthogonalSumFin rootA1 rootA2))) :
    (diagonalLatticeFin ![1, 1, 1, 1, 2, 3]).Represents ℓ := by
  rw [represents_iff_vectors] at h ⊢
  obtain ⟨x, hx⟩ := h
  -- indices
  set i₀ : Fin (k + (1 + 2)) := finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl 0)))
  set i₁ : Fin (k + (1 + 2)) := finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr 0)))
  set i₂ : Fin (k + (1 + 2)) := finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr 1)))
  set iℓ : Fin k → Fin (k + (1 + 2)) := fun s => finSumFinEquiv (Sum.inl s)
  have G : ∀ i j, (standardLattice 9).bilinearForm (x i) (x j) =
      (orthogonalSumFin ℓ (orthogonalSumFin rootA1 rootA2)).gram i j := hx
  have g00 : ∑ l, x i₀ l * x i₀ l = 2 := by
    rw [← standard_bilinearForm, G, orthogonalSumFin_gram_apply]
    simp only [orthogonalSum_gram, fromBlocks_apply₂₂]
    rfl
  have g11 : ∑ l, x i₁ l * x i₁ l = 2 := by
    rw [← standard_bilinearForm, G, orthogonalSumFin_gram_apply]
    simp only [orthogonalSum_gram, fromBlocks_apply₂₂]
    rfl
  have g22 : ∑ l, x i₂ l * x i₂ l = 2 := by
    rw [← standard_bilinearForm, G, orthogonalSumFin_gram_apply]
    simp only [orthogonalSum_gram, fromBlocks_apply₂₂]
    rfl
  have g12 : ∑ l, x i₁ l * x i₂ l = -1 := by
    rw [← standard_bilinearForm, G, orthogonalSumFin_gram_apply]
    simp only [orthogonalSum_gram, fromBlocks_apply₂₂]
    rfl
  have g01 : ∀ l : Fin 9 → ℤ, l = x i₁ ∨ l = x i₂ → ∑ m, x i₀ m * l m = 0 := by
    rintro l (rfl | rfl) <;> rw [← standard_bilinearForm, G, orthogonalSumFin_gram_apply] <;>
      simp only [orthogonalSum_gram, fromBlocks_apply₂₂] <;> rfl
  have gℓ : ∀ s, ∀ j ∈ [i₀, i₁, i₂], ∑ m, x j m * x (iℓ s) m = 0 := by
    intro s j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> rw
        [← standard_bilinearForm, G, orthogonalSumFin_gram_apply] <;> simp
  -- the shape of the roots
  obtain ⟨a, b, c, hab, hac, hbc, ha, hc, hb, hc', hαγ, h0₁, h0₂⟩ :=
    a2_shape (x i₁) (x i₂) g11 g22 g12
  obtain ⟨d, e, hde, hd, he, h0₀⟩ := root_support (x i₀) g00
  have e₁ := fun w => root_entries hac h0₁ w
  have e₂ := fun w => root_entries hbc h0₂ w
  have e₀ := fun w => root_entries hde h0₀ w
  -- the root of `A₁` vanishes at `a, b, c`
  have h01 := g01 _ (Or.inl rfl)
  have h02 := g01 _ (Or.inr rfl)
  rw [show (∑ m, x i₀ m * x i₁ m) = ∑ m, x i₁ m * x i₀ m from
    Finset.sum_congr rfl fun m _ => mul_comm _ _, e₁] at h01
  rw [show (∑ m, x i₀ m * x i₂ m) = ∑ m, x i₂ m * x i₀ m from
    Finset.sum_congr rfl fun m _ => mul_comm _ _, e₂] at h02
  have hval₀ : ∀ l, x i₀ l = 0 ∨ x i₀ l = 1 ∨ x i₀ l = -1 := by
    intro l
    by_cases hl : l = d
    · subst hl; rcases hd with g | g <;> simp [g]
    by_cases hl' : l = e
    · subst hl'; rcases he with g | g <;> simp [g]
    simp [h0₀ l hl hl']
  have hr0c : x i₀ c = 0 := by
    by_contra hne
    have h1 : x i₀ a ≠ 0 := by
      intro h; rw [h, mul_zero, zero_add] at h01
      rcases hc with g | g <;> rw [g] at h01 <;> omega
    have h2 : x i₀ b ≠ 0 := by
      intro h; rw [h, mul_zero, zero_add] at h02
      rcases hc' with g | g <;> rw [g] at h02 <;> omega
    -- three nonzero entries `a, b, c`, but the support is `{d, e}`
    have hsupp : ∀ l, x i₀ l ≠ 0 → l = d ∨ l = e := fun l hl => by
      by_contra h'
      push Not at h'
      exact hl (h0₀ l h'.1 h'.2)
    rcases hsupp a h1 with rfl | rfl <;> rcases hsupp b h2 with h | h <;>
      rcases hsupp c hne with h' | h' <;> simp_all
  have hr0a : x i₀ a = 0 := by
    rw [hr0c, mul_zero, add_zero] at h01
    rcases ha with g | g <;> rw [g] at h01 <;> omega
  have hr0b : x i₀ b = 0 := by
    rw [hr0c, mul_zero, add_zero] at h02
    rcases hb with g | g <;> rw [g] at h02 <;> omega
  have hdS : d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> rcases hd with g | g <;> simp_all
  have heS : e ≠ a ∧ e ≠ b ∧ e ≠ c := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> rcases he with g | g <;> simp_all
  -- the vectors of `ℓ`
  set w : Fin k → Fin 9 → ℤ := fun s => x (iℓ s)
  have hwa : ∀ s, w s a = -(x i₁ c * x i₁ a) * w s c := by
    intro s
    have h := gℓ s i₁ (by simp)
    rw [e₁] at h
    have hsq := sq_pm ha
    linear_combination (x i₁ a) * h - (w s a) * hsq
  have hwb : ∀ s, w s b = -(x i₂ c * x i₂ b) * w s c := by
    intro s
    have h := gℓ s i₂ (by simp)
    rw [e₂] at h
    have hsq := sq_pm hb
    linear_combination (x i₂ b) * h - (w s b) * hsq
  have hwe : ∀ s, w s e = -(x i₀ d * x i₀ e) * w s d := by
    intro s
    have h := gℓ s i₀ (by simp)
    rw [e₀] at h
    have hsq := sq_pm he
    linear_combination (x i₀ e) * h - (w s e) * hsq
  -- the five coordinates
  set S : Finset (Fin 9) := {a, b, c, d, e}
  have hS : Sᶜ.card = 4 := by
    rw [Finset.card_compl]
    have : S.card = 5 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, hdS.1.symm, heS.1.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hdS.2.1.symm, heS.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hdS.2.2.symm, heS.2.2.symm]),
        Finset.card_pair hde]
    rw [this]
    rfl
  have hsumS : ∀ s t, ∑ i ∈ S, w s i * w t i = 3 * (w s c * w t c) + 2 * (w s d * w t d) := by
    intro s t
    simp only [S]
    rw [Finset.sum_insert (by simp [hab, hac, hdS.1.symm, heS.1.symm]),
      Finset.sum_insert (by simp [hbc, hdS.2.1.symm, heS.2.1.symm]),
      Finset.sum_insert (by simp [hdS.2.2.symm, heS.2.2.symm]), Finset.sum_pair hde,
      hwa s, hwa t, hwb s, hwb t, hwe s, hwe t]
    have h1 := sq_pm ha
    have h2 := sq_pm hb
    have h3 := sq_pm hc
    have h4 := sq_pm hc'
    have h5 := sq_pm hd
    have h6 := sq_pm he
    linear_combination (w s c * w t c) * (x i₁ c * x i₁ c) * h1 + (w s c * w t c) * h3 +
      (w s c * w t c) * (x i₂ c * x i₂ c) * h2 + (w s c * w t c) * h4 +
      (w s d * w t d) * (x i₀ d * x i₀ d) * h6 + (w s d * w t d) * h5
  set τ := fun j : Fin 4 => ((Sᶜ.orderIsoOfFin rfl (Fin.cast hS.symm j) : Fin 9))
  refine ⟨fun s => ![w s (τ 0), w s (τ 1), w s (τ 2), w s (τ 3), w s d, w s c], fun s t => ?_⟩
  have hst := G (iℓ s) (iℓ t)
  rw [standard_bilinearForm, sum_split_compl S, orthogonalSumFin_gram_apply] at hst
  simp only [orthogonalSum_gram, fromBlocks_apply₁₁] at hst
  have hcomp : ∑ j : Fin 4, w s (τ j) * w t (τ j) =
      ∑ j : Fin Sᶜ.card, w s (Sᶜ.orderIsoOfFin rfl j) * w t (Sᶜ.orderIsoOfFin rfl j) := by
    rw [← (finCongr hS.symm).sum_comp]
    rfl
  rw [diagonalLatticeFin_bilinearForm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.sum_univ_four] at hcomp
  rw [← hst, hsumS s t, ← hcomp]
  simp
  ring

end KimKimOh
