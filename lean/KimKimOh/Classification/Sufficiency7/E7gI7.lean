import KimKimOh.Classification.Sufficiency7.A2I8Main
import KimKimOh.Genus.A2I8.Genus
import KimKimOh.Genus.A2I8.Local

/-!
# `E₇g ⊥ I₇` is 7-universal (Oh, Theorem 3.3), given the remaining case

A lattice `S` of rank 7 is represented by `A₂ ⊥ I₈` over every `ℤ_p` (`A2I8.represents7`), hence by
`A₂ ⊥ I₈` or by `E₇g ⊥ I₂`, the two classes of the genus (`A2I8.represents_A2I8_or_E7gI2`). The
second is contained in `E₇g ⊥ I₇`; in the first, `represents_of_A2I8` (given `HardCase7`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

theorem gA2I8_eq_block : A2I8.gA2I8 = block 1 := by decide +kernel

theorem dB8_eq_gA2I8 : Pieces.dB 8 = A2I8.gA2I8 := by decide +kernel

/-- `E₇g ⊥ I₂ ⊂ E₇g ⊥ I₇`. -/
def jE7gI2 : Matrix (Fin 15) (Fin 10) ℤ := Matrix.of fun a b => if (a : ℕ) = b then 1 else 0

theorem jE7gI2_gram : jE7gI2ᵀ * gE7gI7 * jE7gI2 = A2I8.gE7gI2 := by decide +kernel

/-- **`E₇g ⊥ I₇` is 7-universal**, given `HardCase7`. -/
theorem isUniversal_E7gI7_of (H : HardCase7) :
    (orthogonalSumFin gluedE7 (standardLattice 7)).IsUniversal 7 := by
  refine isUniversal_of_rank _ 7 fun S => ?_
  rcases A2I8.represents_A2I8_or_E7gI2 S (fun p hp => by
      rw [← dB8_eq_gA2I8]; exact A2I8.represents7 S.gram S.gram_isSymm.eq
          S.gram_det_pos.ne' p hp) with
    ⟨X, hX⟩ | ⟨X, hX⟩
  · exact represents_of_A2I8 H S X (by rw [← gA2I8_eq_block]; exact hX)
  · refine ⟨jE7gI2 * X, ?_⟩
    rw [← hX, ← jE7gI2_gram]
    simp only [transpose_mul, Matrix.mul_assoc]

end KimKimOh.Classification.Sufficiency7
