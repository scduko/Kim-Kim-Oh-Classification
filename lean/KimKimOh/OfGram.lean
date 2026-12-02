import KimKimOh.Classification.Lattices

/-!
# Lattices of rank 1, 2 and 3 from their Gram entries

* `ofGram1 m`, `ofGram2 d e f`, `ofGram3 a b c u v w`: the lattices with Gram matrices `[m]`,
  `[[d, e], [e, f]]` and `[[a, u, v], [u, b, w], [v, w, c]]`, positive definite by Sylvester's
  criterion (the leading principal minors are positive).
* `bracketLattice2 a b c` and `bracketLattice3 a b c d e`: Kim–Kim–Oh's `[a, b, c]` and
  `[a, b, c, d, e]`, with Gram matrices `[[a, b], [b, c]]` and `[[a, b, 0], [b, c, d], [0, d, e]]`;
  the positivity conditions default to `decide`.

The named blocks of Kim–Kim–Oh's lists (`bracket213`, `bracket214`, `bracket21212`,
`bracket21213`, in `KimKimOh/Classification/Lattices.lean`) are these general constructions
(`bracketLattice2_eq_bracket213`, …).
-/

namespace KimKimOh

open Matrix GramLattice

/-- The binary lattice `[d, e, f]`, with Gram matrix `[[d, e], [e, f]]`. -/
def ofGram2 (d e f : ℤ) (hd : 0 < d) (hδ : 0 < d * f - e * e) : GramLattice (Fin 2) where
  gram := !![d, e; e, f]
  posDef := by
    have hpos : ∀ i : Fin 2, 0 < ![d * d * d, d * (d * f - e * e)] i := by
      intro i
      fin_cases i
      · exact mul_pos (mul_pos hd hd) hd
      · exact mul_pos hd hδ
    refine (diagonalLattice _ hpos).posDef_of_pullback (M := !![d, -e; 0, d]) ?_ ?_
    · rw [det_fin_two]
      simp
      exact hd.ne'
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagonalLattice, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | (left; ring1)

@[simp] theorem ofGram2_gram (d e f : ℤ) (hd : 0 < d) (hδ : 0 < d * f - e * e) :
    (ofGram2 d e f hd hδ).gram = !![d, e; e, f] :=
  rfl

theorem ofGram2_bilinearForm (d e f : ℤ) (hd : 0 < d) (hδ : 0 < d * f - e * e) (y z : Fin 2 → ℤ) :
    (ofGram2 d e f hd hδ).bilinearForm y z =
      d * y 0 * z 0 + e * (y 0 * z 1 + y 1 * z 0) + f * y 1 * z 1 := by
  simp [bilinearForm, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem ofGram2_quadraticForm (d e f : ℤ) (hd : 0 < d) (hδ : 0 < d * f - e * e) (y : Fin 2 → ℤ) :
    (ofGram2 d e f hd hδ).quadraticForm y = d * y 0 ^ 2 + 2 * e * y 0 * y 1 + f * y 1 ^ 2 := by
  rw [quadraticForm, ofGram2_bilinearForm]
  ring

/-- The unary lattice `⟨m⟩`. -/
def ofGram1 (m : ℤ) (hm : 0 < m) : GramLattice (Fin 1) :=
  diagonalLatticeFin ![m] (fun i => by fin_cases i; exact hm)

theorem ofGram1_bilinearForm (m : ℤ) (hm : 0 < m) (y z : Fin 1 → ℤ) :
    (ofGram1 m hm).bilinearForm y z = m * y 0 * z 0 := by
  simp [ofGram1, diagonalLatticeFin, diagonalLattice, bilinearForm, dotProduct, mulVec]
  ring

/-- The ternary lattice `Γ(a, b, c; u, v, w)`, with Gram matrix
`[[a, u, v], [u, b, w], [v, w, c]]`. -/
def ofGram3 (a b c u v w : ℤ) (ha : 0 < a) (hδ : 0 < a * b - u * u)
    (hD : 0 < a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u) :
    GramLattice (Fin 3) where
  gram := !![a, u, v; u, b, w; v, w, c]
  posDef := by
    have hpos : ∀ i : Fin 3, 0 < ![a, a * (a * b - u * u), (a * b - u * u) *
        (a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u)] i := by
      intro i
      fin_cases i
      · exact ha
      · exact mul_pos ha hδ
      · exact mul_pos hδ hD
    refine (diagonalLattice _ hpos).posDef_of_pullback
      (M := !![1, -u, u * w - b * v; 0, a, u * v - a * w; 0, 0, a * b - u * u]) ?_ ?_
    · rw [det_fin_three]
      simp
      exact ⟨ha.ne', hδ.ne'⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagonalLattice, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

@[simp] theorem ofGram3_gram (a b c u v w : ℤ) (ha : 0 < a) (hδ : 0 < a * b - u * u)
    (hD : 0 < a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u) :
    (ofGram3 a b c u v w ha hδ hD).gram = !![a, u, v; u, b, w; v, w, c] :=
  rfl

/-! ### Kim–Kim–Oh's brackets -/

/-- Kim–Kim–Oh's binary lattice `[a, b, c]`, with Gram matrix `[[a, b], [b, c]]`. -/
def bracketLattice2 (a b c : ℤ) (h₁ : 0 < a := by decide) (h₂ : 0 < a * c - b * b := by decide) :
    GramLattice (Fin 2) :=
  ofGram2 a b c h₁ h₂

/-- Kim–Kim–Oh's ternary lattice `[a, b, c, d, e]`, with Gram matrix
`[[a, b, 0], [b, c, d], [0, d, e]]`. -/
def bracketLattice3 (a b c d e : ℤ) (h₁ : 0 < a := by decide) (h₂ : 0 < a * c - b * b := by decide)
    (h₃ : 0 < a * c * e + 2 * b * 0 * d - a * d * d - c * 0 * 0 - e * b * b := by decide) :
    GramLattice (Fin 3) :=
  ofGram3 a c e b 0 d h₁ h₂ h₃

theorem bracketLattice2_eq_bracket213 : bracketLattice2 2 1 3 = bracket213 :=
  GramLattice.ext (by decide)

theorem bracketLattice2_eq_bracket214 : bracketLattice2 2 1 4 = bracket214 :=
  GramLattice.ext (by decide)

theorem bracketLattice3_eq_bracket21212 : bracketLattice3 2 1 2 1 2 = bracket21212 :=
  GramLattice.ext (by decide)

theorem bracketLattice3_eq_bracket21213 : bracketLattice3 2 1 2 1 3 = bracket21213 :=
  GramLattice.ext (by decide)

end KimKimOh
