import KimKimOh.Genus.E8A2.Mass
import KimKimOh.Genus.E8A2.Aut
import KimKimOh.Genus.Common
import KimKimOh.Classification.LatticesE

/-!
# `E₈ ⊥ A₂` has class number one

The mass of the genus is `1/8360755200` (`mass_gE8A2`, the Conway–Sloane formula) and
`|Aut(E₈ ⊥ A₂)| = |Aut E₈| · |Aut A₂| = 696729600 · 12 = 8360755200` (`card_aut_gE8A2`), so the
genus has one class (`encard_gE8A2`): a lattice represented by `E₈ ⊥ A₂` over every `ℤ_p` is
represented by `E₈ ⊥ A₂` (`localGlobal`).
-/

open Matrix

namespace KimKimOh.E8A2

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass QuadFormsKB.Siegel.Kneser GramLattice

/-- `E₈ ⊥ A₂` as a lattice. -/
abbrev latticeE8A2 : GramLattice (Fin 10) := orthogonalSumFin rootE8 rootA2

theorem latticeE8A2_gram : latticeE8A2.gram = gE8A2 := by decide +kernel

/-- **Class number one.** -/
theorem encard_gE8A2 : (genusClasses (ofMatrixZ gE8A2)).encard ≤ 1 := by
  have h := genusClasses_eq_of_sum_eq_mass posDef_gE8A2 (fun _ : Fin 1 => ofMatrixZ gE8A2)
    (fun _ => SameGenus.refl _) (fun i j _ => Subsingleton.elim i j)
    (by rw [Fin.sum_univ_one, card_aut_gE8A2, mass_gE8A2]; norm_num)
  rw [h, Set.range_const, Set.encard_singleton]

/-- **The local–global principle for `E₈ ⊥ A₂`.** -/
theorem localGlobal {v : ℕ} (T : GramLattice (Fin v))
    (h : ∀ p : ℕ, p.Prime → LocallyRepresents gE8A2 T.gram p) :
    ∃ H : Matrix (Fin 10) (Fin v) ℤ, Hᵀ * gE8A2 * H = T.gram :=
  matrix_of_represents gE8A2_transpose T
    (Watson1963.rep_of_encard_le_one posDef_gE8A2 (posDef_ofMatrixZ T)
    (fun p _ => representsOver_of_locallyRepresents latticeE8A2 (Equiv.refl _) gE8A2
      (by rw [latticeE8A2_gram]; rfl) T p
      (by rw [latticeE8A2_gram]; exact h p Fact.out)) encard_gE8A2)

end KimKimOh.E8A2
