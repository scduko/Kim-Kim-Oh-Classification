import KimKimOh.Genus.TwoAdicI.I10
import KimKimOh.Genus.TwoAdicI.I11
import KimKimOh.Genus.KimOh9Local

/-!
# `I_{n+3}` represents every form of rank `n` over every `ℤ_p`, for `n = 7, 8`

At `2` by the tables of witnesses (`I10.rep_two`, `I11.rep_two`). At an odd prime, `I_{n+3} = ⟨1⟩ ⊥
I_{n+2}` with `I_{n+2}` locally `(n-1)`-universal (`SplitOne.split_one_odd`), starting from `I₉`
(`KimOh9.rep6`).
-/

open Matrix

namespace KimKimOh.TwoAdicI

open Local NAry

theorem one_eq_orthogonalSumFin1 (n : ℕ) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
    orthogonalSumFin1 1 (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]

/-- **`I₁₀` represents every form of rank 7 over every `ℤ_p`.** -/
theorem represents7 (T : Matrix (Fin 7) (Fin 7) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) (p : ℕ)
    (hp : p.Prime) :
    LocallyRepresents (1 : Matrix (Fin 10) (Fin 10) ℤ) T p := by
  by_cases h2 : p = 2
  · subst h2; exact I10.rep_two T hT hdet
  have : Fact p.Prime := ⟨hp⟩
  rw [one_eq_orthogonalSumFin1 9]
  exact SplitOne.split_one_odd (k := 3) h2 (fun T₆ h h' => by
    simpa [KimOh9.gram_std9] using KimOh9.rep6 T₆ h h' p hp) T hT hdet

/-- **`I₁₁` represents every form of rank 8 over every `ℤ_p`.** -/
theorem represents8 (T : Matrix (Fin 8) (Fin 8) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) (p : ℕ)
    (hp : p.Prime) :
    LocallyRepresents (1 : Matrix (Fin 11) (Fin 11) ℤ) T p := by
  by_cases h2 : p = 2
  · subst h2; exact I11.rep_two T hT hdet
  have : Fact p.Prime := ⟨hp⟩
  rw [one_eq_orthogonalSumFin1 10]
  exact SplitOne.split_one_odd (k := 4) h2 (fun T₇ h h' => represents7 T₇ h h' p hp) T hT hdet

end KimKimOh.TwoAdicI
