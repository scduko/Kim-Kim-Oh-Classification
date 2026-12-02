import KimKimOh.Genus.E7A1.Mass
import KimKimOh.Genus.E7A1.Aut
import KimKimOh.Genus.E8A2.ClassOne

/-!
# `E₇ ⊥ A₁` has class number one

The mass of the genus is `1/5806080` (`mass_gE7A1`, the Conway–Sloane formula) and
`|Aut(E₇ ⊥ A₁)| ≤ 5806080` (`card_aut_K71_le`, from `Aut(E₈)`), so every lattice of the genus is
isometric to `E₇ ⊥ A₁` (`QuadFormsKB.Lattices.exists_intEquiv_of_mass_le`; `encard_gE7A1`): a
lattice represented by `E₇ ⊥ A₁` over every `ℤ_p` is represented by `E₇ ⊥ A₁` (`localGlobal`).
-/

open Matrix

namespace KimKimOh.E7A1

open QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane
  QuadFormsKB.ConwaySloane.Mass GramLattice

/-- `E₇ ⊥ A₁` as a lattice. -/
abbrev latticeE7A1 : GramLattice (Fin 8) := orthogonalSumFin rootE7 rootA1

theorem latticeE7A1_gram : latticeE7A1.gram = gE7A1 := by decide +kernel

/-- **Class number one.** -/
theorem encard_gE7A1 : (genusClasses (ofMatrixZ gE7A1)).encard ≤ 1 := by
  have hcard : Nat.card (Aut (ofMatrixZ gE7A1)) ≤ 5806080 := card_aut_K71_le
  have hpos : 0 < Nat.card (Aut (ofMatrixZ gE7A1)) := by
    have : Finite (Aut (ofMatrixZ gE7A1)) := finite_aut_K71
    exact Nat.card_pos
  have key : ∀ Q' : QuadForm ℤ 8, SameGenus (ofMatrixZ gE7A1) Q' →
      IntEquiv (ofMatrixZ gE7A1) Q' := by
    intro Q' hQ'
    obtain ⟨_, h⟩ := QuadFormsKB.Lattices.exists_intEquiv_of_mass_le posDef_gE7A1
      (fun _ : Fin 1 => ofMatrixZ gE7A1) (fun _ => SameGenus.refl _)
      (fun i j _ => Subsingleton.elim i j)
      (fun _ => (1 / 5806080 : ℝ))
      (fun _ => by
        rw [one_div]
        exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hcard))
      (by rw [Fin.sum_univ_one, mass_gE7A1]) hQ'
    exact h
  refine Set.encard_le_one_iff.mpr fun a b ha hb => ?_
  obtain ⟨Qa, rfl, hQa⟩ := ha
  obtain ⟨Qb, rfl, hQb⟩ := hb
  exact classOf_eq_classOf_iff.mpr ((key Qa hQa).symm.trans (key Qb hQb))

/-- **The local–global principle for `E₇ ⊥ A₁`.** -/
theorem localGlobal {v : ℕ} (T : GramLattice (Fin v))
    (h : ∀ p : ℕ, p.Prime → LocallyRepresents gE7A1 T.gram p) :
    ∃ H : Matrix (Fin 8) (Fin v) ℤ, Hᵀ * gE7A1 * H = T.gram :=
  matrix_of_represents gE7A1_transpose T
    (Watson1963.rep_of_encard_le_one posDef_gE7A1 (posDef_ofMatrixZ T)
    (fun p _ => representsOver_of_locallyRepresents latticeE7A1 (Equiv.refl _) gE7A1
      (by rw [latticeE7A1_gram]; rfl) T p
      (by rw [latticeE7A1_gram]; exact h p Fact.out)) encard_gE7A1)

end KimKimOh.E7A1
