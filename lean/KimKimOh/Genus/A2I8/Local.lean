import KimKimOh.Genus.TwoAdicI.A2I8
import KimKimOh.Genus.List4.I5A2

/-!
# `A₂ ⊥ I₈` is locally 7-universal

At `2` by the table of witnesses (`TwoAdicI.A2I8.rep_two`: `I₁₁`-witnesses whose first three rows
add up to zero). At an odd prime, `I₈ ⊥ A₂ = ⟨1⟩ ⊥ ⟨1⟩ ⊥ ⟨1⟩ ⊥ (I₅ ⊥ A₂)` with `I₅ ⊥ A₂` locally
4-universal (`List4.I5A2.rep4`), so three steps of `SplitOne.split_one_odd` give rank 7; a
permutation of the coordinates (`P8`) moves `A₂` to the front (`Pieces.dB 8`).
-/

open Matrix

namespace KimKimOh.A2I8

open Local NAry Pieces

/-- `I_k ⊥ A₂`, with `A₂` in the last two coordinates. -/
abbrev kA (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
  (orthogonalSumFin (standardLattice k) rootA2).gram

theorem kA8_eq : kA 8 = orthogonalSumFin1 1 (kA 7) := by decide +kernel
theorem kA7_eq : kA 7 = orthogonalSumFin1 1 (kA 6) := by decide +kernel
theorem kA6_eq : kA 6 = orthogonalSumFin1 1 ClassNumberOneN.I5A2.M.gram := by decide +kernel

/-- Moves `A₂` from the last two coordinates to the first two. -/
def P8 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun a b => if (b : ℕ) < 8 then (if (a : ℕ) = b + 2 then 1 else 0)
    else if (a : ℕ) + 8 = b then 1 else 0

theorem P8_gram : P8ᵀ * dB 8 * P8 = kA 8 := by decide +kernel

/-- **`A₂ ⊥ I₈` represents every form of rank 7 over every `ℤ_p`.** -/
theorem represents7 (T : Matrix (Fin 7) (Fin 7) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) (p : ℕ)
    (hp : p.Prime) :
    LocallyRepresents (dB 8) T p := by
  by_cases h2 : p = 2
  · subst h2; exact TwoAdicI.A2I8.rep_two T hT hdet
  have : Fact p.Prime := ⟨hp⟩
  refine (locallyRepresents_of_eq P8 P8_gram p).trans ?_
  rw [kA8_eq]
  refine SplitOne.split_one_odd (k := 3) h2 (fun T₆ h₆ d₆ => ?_) T hT hdet
  rw [kA7_eq]
  refine SplitOne.split_one_odd (k := 2) h2 (fun T₅ h₅ d₅ => ?_) T₆ h₆ d₆
  rw [kA6_eq]
  exact SplitOne.split_one_odd (k := 1) h2 (fun T₄ h₄ d₄ => List4.I5A2.rep4 T₄ h₄ d₄ p hp) T₅ h₅ d₅

end KimKimOh.A2I8
