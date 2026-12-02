import KimKimOh.Genus.TwoAdicI.I8A1
import KimKimOh.Genus.List4.I6A1
import KimKimOh.Genus.I8A1.Defs

/-!
# `I₈ ⊥ A₁` is locally 6-universal

At `2` by the table of witnesses (`TwoAdicI.I8A1.rep_two`: `I₁₀`-witnesses with equal last two
rows). At an odd prime, `I₈ ⊥ A₁ = ⟨1⟩ ⊥ ⟨1⟩ ⊥ (I₆ ⊥ A₁)` with `I₆ ⊥ A₁` locally 4-universal
(`List4.I6A1.rep4`), so two steps of `SplitOne.split_one_odd` give rank 6.
-/

open Matrix

namespace KimKimOh.I8A1

open Local NAry Pieces

theorem gI8A1_eq_dA : gI8A1 = dA 8 := by decide

theorem dA8_eq : dA 8 = orthogonalSumFin1 1 (dA 7) := by decide

theorem dA7_eq : dA 7 = orthogonalSumFin1 1 (dA 6) := by decide

theorem dA6_eq : dA 6 = ClassNumberOneN.I6A1.M.gram := by rw [ClassNumberOneN.I6A1.M_gram]; decide

/-- `I₇ ⊥ A₁` represents every form of rank 5 over `ℤ_p`, `p` odd. -/
theorem represents5_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (T : Matrix (Fin 5) (Fin 5) ℤ) (hT : Tᵀ = T)
    (hdet : T.det ≠ 0) : LocallyRepresents (dA 7) T p := by
  rw [dA7_eq]
  exact SplitOne.split_one_odd (k := 1) hp2 (fun T₄ h h' => by
    rw [dA6_eq]; exact List4.I6A1.rep4 T₄ h h' p Fact.out) T hT hdet

/-- **`I₈ ⊥ A₁` represents every form of rank 6 over every `ℤ_p`.** -/
theorem represents6 (T : Matrix (Fin 6) (Fin 6) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) (p : ℕ)
    (hp : p.Prime) :
    LocallyRepresents gI8A1 T p := by
  rw [gI8A1_eq_dA]
  by_cases h2 : p = 2
  · subst h2; exact TwoAdicI.I8A1.rep_two T hT hdet
  have : Fact p.Prime := ⟨hp⟩
  rw [dA8_eq]
  exact SplitOne.split_one_odd (k := 2) h2 (fun T₅ h h' => represents5_odd h2 T₅ h h') T hT hdet

end KimKimOh.I8A1
