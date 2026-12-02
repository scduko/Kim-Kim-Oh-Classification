import KimKimOh.Genus.KimOh9D8
import KimKimOh.Genus.KimOh9Local
import KimKimOh.Genus.Kko112
import KimKimOh.Bridge.Transfer
import KimKimOh.Reduced
import QuadFormsKB.Literature.OMeara.Sec106Rank13Classes
import QuadFormsKB.Literature.OMeara.Sec106Rank13Mass

/-!
# Kim–Oh: `I₉` represents every senary lattice of even determinant

Kim–Oh, *J. Number Theory* 63 (1997), Proposition 3.1. A senary lattice `ℓ` represented by `I₉` over
every `ℤ_p` is represented by a lattice in the genus of `I₉`, which consists of the classes of `I₉`
and `E₈ ⊥ I₁` (O'Meara 106:13, in QuadFormsKB: `intEquiv_of_sameGenus_sumSq_nine`). If `E₈ ⊥ I₁`
represents `ℓ`, write a basis vector `v₀` with `B(v₀, ℓ)` even (`det ℓ` is even); its
`I₁`-coordinate is even, so the projections to `E₈` satisfy the hypothesis of
`exists_represents_I8`, and `ℓ` is represented by `I₈ ⊥ I₁ = I₉`.
-/

open Matrix QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.Lattices QuadFormsKB.LocalDensity

namespace KimKimOh.KimOh9

open GramLattice

/-- `E₈ ⊥ I₁`, in QuadFormsKB's coordinates. -/
abbrev gE : Matrix (Fin 9) (Fin 9) ℤ := ConwaySloane.Mass.sumI e8Data.G 1

theorem e8Data_G : e8Data.G = G := by decide +kernel

theorem gE_transpose : gEᵀ = gE := by decide +kernel

/-- **The genus of `I₉`.** A senary lattice represented by `I₉` over every `ℤ_p` is represented by
`I₉` or by `E₈ ⊥ I₁`. -/
theorem represents_I9_or_E8
    (h6 : ∀ (ℓ : GramLattice (Fin 6)) (p : ℕ),
    p.Prime → LocallyRepresents (standardLattice 9).gram ℓ.gram p)
    (ℓ : GramLattice (Fin 6)) :
    (standardLattice 9).Represents ℓ ∨ ∃ X : Matrix (Fin 9) (Fin 6) ℤ, Xᵀ * gE * X = ℓ.gram := by
  have hg : (1 : Matrix (Fin 9) (Fin 9) ℤ) =
      (standardLattice 9).gram.submatrix (Equiv.refl _) (Equiv.refl _) := by
    rw [gram_std9]; rfl
  have hloc : ∀ (p : ℕ) [Fact p.Prime], Watson1963.RepOver ℤ_[p] (ofMatrixZ 1) (ofMatrixZ ℓ.gram) :=
    fun p _ => representsOver_of_locallyRepresents (standardLattice 9) (Equiv.refl _) 1 hg ℓ p
        (h6 ℓ p Fact.out)
  obtain ⟨f', hgen, hr⟩ := Watson1963.exists_sameGenus_rep (posDef_ofMatrixZ_one 9)
    (posDef_ofMatrixZ ℓ) hloc
  rw [← sumSq_eq_ofMatrixZ_one] at hgen
  rcases intEquiv_of_sameGenus_sumSq_nine hgen with h | h
  · left
    refine represents_of_represents (standardLattice 9) (Equiv.refl _) 1 hg ℓ ?_
    rw [← sumSq_eq_ofMatrixZ_one]
    exact Watson1963.Rep.of_intEquiv_left (IsometricGL.symm h) hr
  · right
    exact matrix_of_represents gE_transpose ℓ
        (Watson1963.Rep.of_intEquiv_left (IsometricGL.symm h) hr)

/-! ### The `E₈ ⊥ I₁` branch -/

/-- `exists_represents_I8` with the radical vector at any index. -/
theorem exists_represents_I8' (Y : Matrix (Fin 8) (Fin 6) ℤ) (k : Fin 6)
    (hk : ∀ j, 2 ∣ (Yᵀ * G * Y) k j) :
    ∃ Z : Matrix (Fin 8) (Fin 6) ℤ, Zᵀ * Z = Yᵀ * G * Y := by
  set σ := Equiv.swap 0 k
  have h0 : ∀ j, 2 ∣ ((Y.submatrix id σ)ᵀ * G * Y.submatrix id σ) 0 j := by
    intro j
    have : ((Y.submatrix id σ)ᵀ * G * Y.submatrix id σ) = (Yᵀ * G * Y).submatrix σ σ := by
      ext a b; simp [Matrix.mul_apply, transpose_apply]
    rw [this, submatrix_apply, Equiv.swap_apply_left]
    exact hk _
  obtain ⟨Z, hZ⟩ := exists_represents_I8 _ h0
  refine ⟨Z.submatrix id σ, ?_⟩
  have e1 : (Z.submatrix id σ)ᵀ * Z.submatrix id σ = (Zᵀ * Z).submatrix σ σ := by
    ext a b; simp [Matrix.mul_apply, transpose_apply]
  have e2 : (Y.submatrix id σ)ᵀ * G * Y.submatrix id σ = (Yᵀ * G * Y).submatrix σ σ := by
    ext a b; simp [Matrix.mul_apply, transpose_apply]
  rw [e1, hZ, e2]
  ext a b; simp [σ, Equiv.swap_apply_self]

/-- The `E₈` rows of a matrix with rows indexed by `Fin 9`. -/
def topRows (X : Matrix (Fin 9) (Fin 6) ℤ) : Matrix (Fin 8) (Fin 6) ℤ :=
  Matrix.of fun a j => X a.castSucc j

theorem gE_split (X : Matrix (Fin 9) (Fin 6) ℤ) (i j : Fin 6) :
    (Xᵀ * gE * X) i j = ((topRows X)ᵀ * G * topRows X) i j +
    X (Fin.last 8) i * X (Fin.last 8) j := by
  simp only [Matrix.mul_apply, transpose_apply, topRows, of_apply, Fin.sum_univ_castSucc,
    ConwaySloane.Mass.sumI_apply, e8Data_G]
  simp [Fin.ext_iff, Finset.sum_add_distrib, add_mul]

theorem one_split (X : Matrix (Fin 9) (Fin 6) ℤ) (i j : Fin 6) :
    (Xᵀ * (1 : Matrix (Fin 9) (Fin 9) ℤ) * X) i j =
      ((topRows X)ᵀ * topRows X) i j + X (Fin.last 8) i * X (Fin.last 8) j := by
  simp only [Matrix.mul_one, Matrix.mul_apply, transpose_apply, topRows, of_apply,
      Fin.sum_univ_castSucc]

/-- The determinant of the identity with row `k` replaced by `c` is `c k`. -/
theorem det_one_updateRow (k : Fin 6) (c : Fin 6 → ℤ) :
    ((1 : Matrix (Fin 6) (Fin 6) ℤ).updateRow k c).det = c k := by
  have : c = ∑ i, c i • (1 : Matrix (Fin 6) (Fin 6) ℤ) i := by
    ext j; simp [Matrix.one_apply, Finset.sum_apply]
  rw [this, det_updateRow_sum, det_one, smul_eq_mul, mul_one]
  simp [Matrix.one_apply, Finset.sum_apply]

/-- **The `E₈ ⊥ I₁` branch of Kim–Oh's proof.** -/
theorem represents_of_E8 (ℓ : GramLattice (Fin 6)) (hev : 2 ∣ ℓ.gram.det)
    (X : Matrix (Fin 9) (Fin 6) ℤ)
    (hX : Xᵀ * gE * X = ℓ.gram) : (standardLattice 9).Represents ℓ := by
  classical
  -- a vector `c` with `ℓ c ≡ 0 (mod 2)` and an odd coordinate `c k = 1`
  set M2 := ℓ.gram.map (Int.castRingHom (ZMod 2))
  have hdet2 : M2.det = 0 := by
    have e : M2.det = Int.castRingHom (ZMod 2) ℓ.gram.det := (RingHom.map_det _ _).symm
    rw [e, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hev
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet2
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  set c : Fin 6 → ℤ := fun j => ((v j).val : ℤ)
  have hck : c k = 1 := by
    have : v k = 1 := zmod2_eq_one hk
    show ((v k).val : ℤ) = 1
    rw [this]; rfl
  have hc2 (b : Fin 6) : 2 ∣ ∑ a, ℓ.gram b a * c a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have := congrFun hv b
    simp only [mulVec, dotProduct, M2, map_apply, Pi.zero_apply, eq_intCast] at this
    push_cast
    convert this using 2 with a
    simp [c]
  -- the change of basis with `k`-th vector `c`
  set U : Matrix (Fin 6) (Fin 6) ℤ := ((1 : Matrix (Fin 6) (Fin 6) ℤ).updateRow k c)ᵀ
  have hU : IsUnit U.det := by
    rw [det_transpose, det_one_updateRow, hck]; exact isUnit_one
  have hUk (a : Fin 6) : U a k = c a := by simp [U, updateRow_self]
  set ℓ' := ℓ.conj U hU
  set X' := X * U
  have hX' : X'ᵀ * gE * X' = ℓ'.gram := by
    simp only [X', ℓ', conj_gram, transpose_mul, ← hX, Matrix.mul_assoc]
  -- `ℓ'` has a radical vector modulo 2 at index `k`
  have hsym (a b : Fin 6) : ℓ.gram b a = ℓ.gram a b := by
    simpa using congrFun (congrFun ℓ.gram_isSymm.eq a) b
  have hrad (j : Fin 6) : 2 ∣ ℓ'.gram k j := by
    simp only [ℓ', conj_gram, Matrix.mul_apply, transpose_apply, hUk]
    have : (∑ x, (∑ a, c a * ℓ.gram a x) * U x j) = ∑ x, (∑ a, ℓ.gram x a * c a) * U x j := by
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [hsym]; ring
    rw [this]
    exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (hc2 x) _
  set Y := topRows X'
  set t := X' (Fin.last 8)
  have hsplit (i j : Fin 6) : ℓ'.gram i j = (Yᵀ * G * Y) i j + t i * t j := by
    rw [← hX', gE_split]
  -- the `I₁`-coordinate of the radical vector is even
  have ht : 2 ∣ t k := by
    have h1 := hrad k
    rw [hsplit, gram_entry, norm_eq] at h1
    have h2 : 2 ∣ t k * t k := by
      have := (Int.dvd_add_right (dvd_mul_right 2 _)).mp h1; exact this
    exact (Int.prime_two.dvd_or_dvd h2).elim id id
  have hY (j : Fin 6) : 2 ∣ (Yᵀ * G * Y) k j := by
    have h1 := hrad j
    rw [hsplit] at h1
    exact (Int.dvd_add_left (dvd_mul_of_dvd_left ht _)).mp h1
  obtain ⟨Z, hZ⟩ := exists_represents_I8' Y k hY
  -- `I₉ = I₈ ⊥ I₁` represents `ℓ'`
  set X'' : Matrix (Fin 9) (Fin 6) ℤ :=
      Matrix.of fun b j => Fin.lastCases (t j) (fun b' => Z b' j) b
  have htop : topRows X'' = Z := by ext a j; simp [X'', topRows]
  have hlast : X'' (Fin.last 8) = t := by ext j; simp only [X'', of_apply, Fin.lastCases_last]
  have hrep : (standardLattice 9).Represents ℓ' := by
    refine ⟨X'', ?_⟩
    rw [gram_std9]
    ext i j
    rw [one_split, htop, hlast, hZ, hsplit]
  exact hrep.trans (conj_represents ℓ U hU)

/-- **Kim–Oh, Proposition 3.1**, from the local 6-universality of `I₉`. -/
theorem kimOh9_of_local
    (h6 : ∀ (ℓ : GramLattice (Fin 6)) (p : ℕ),
    p.Prime → LocallyRepresents (standardLattice 9).gram ℓ.gram p) :
    ∀ ℓ : GramLattice (Fin 6), 2 ∣ ℓ.gram.det → (standardLattice 9).Represents ℓ := fun ℓ hev =>
  (represents_I9_or_E8 h6 ℓ).elim id fun ⟨X, hX⟩ => represents_of_E8 ℓ hev X hX

/-- **Kim–Oh, Proposition 3.1: `I₉` represents every senary lattice of even determinant.** -/
theorem kimOh9 : ∀ ℓ : GramLattice (Fin 6), 2 ∣ ℓ.gram.det → (standardLattice 9).Represents ℓ :=
  kimOh9_of_local fun ℓ p hp => rep6 ℓ.gram ℓ.gram_isSymm.eq ℓ.gram_det_pos.ne' p hp

end KimKimOh.KimOh9
