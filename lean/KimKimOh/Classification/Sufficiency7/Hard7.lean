import KimKimOh.Classification.Sufficiency7.Hard7Two
import KimKimOh.Classification.Sufficiency7.E7gI7

/-!
# The remaining case of `E₇g ⊥ I₇`, and its 7-universality (Oh, Theorem 3.3)

In `HardCase7`, `X` represents `S` by `A₂ ⊥ I₈`, and the `I₈` part `Z` has annihilators `{0, w}`
modulo 2 (`weight w = 7`) and `{0, ±v}` modulo 3 (`v` of full support). Then `S = X₂ᵀ A₂ X₂ + Zᵀ Z`,
and:
* `Zᵀ Z` is nondegenerate modulo 2 and modulo 3 (`not_dvd_det_gram`): the annihilator is spanned by
  an anisotropic vector, `w · w = weight w = 7` and `v · v = 8` (`det_gram_ne_zero`, by the rank);
* after a signed permutation of the rows (`normalize7`), which does not change `Zᵀ Z`, the column
  sums are `≡ 0 (mod 3)` and the sums of the first seven rows are even;
* so `Zᵀ Z` is represented by `A₂ ⊥ I₇` over every `ℤ_p` (`locallyRepresents_I8`,
  `locallyRepresents_three`, `locallyRepresents_two`), hence by `A₂ ⊥ I₇` or `E₇g ⊥ I₁`
  (`A2I7.represents_A2I7_or_E7gI1`), and `S` by `A₂ ⊥ A₂ ⊥ I₇` or by `A₂ ⊥ E₇g ⊥ I₁`. Both lie in
  `E₇g ⊥ I₇` (`jA2A2_gram`: `A₂ ⊥ A₂ ⊂ E₇g`; `jA2E7g_gram`: `A₂ ⊂ I₃`).
-/

open Matrix

namespace KimKimOh.Classification.Sufficiency7

open EvenCoords Classification.Sufficiency6 Local A2I7

/-! ### Nondegeneracy modulo `p` -/

/-- **A nondegenerate Gram matrix**: if the left kernel of `Z` (over a field, `n + 1` rows and `n`
columns) is spanned by an anisotropic vector, `det (Zᵀ Z) ≠ 0`. -/
theorem det_gram_ne_zero {K : Type*} [Field K] {n : ℕ} (Z : Matrix (Fin (n + 1)) (Fin n) K)
    (w : Fin (n + 1) → K) (hww : w ⬝ᵥ w ≠ 0) (hspan : ∀ u, u ᵥ* Z = 0 → ∃ c : K, u = c • w) :
    (Zᵀ * Z).det ≠ 0 := by
  intro h
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hx : (Z *ᵥ y) ᵥ* Z = 0 := by rw [← mulVec_transpose, mulVec_mulVec, hy]
  obtain ⟨c, hc⟩ := hspan _ hx
  have hxx : (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y) = 0 := by rw [dotProduct_mulVec, hx, zero_dotProduct]
  rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hxx
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hxx with h | h
    · exact h
    · exact (mul_eq_zero.mp h).resolve_right hww
  have hZy : y ∈ LinearMap.ker Z.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, hc, hc0, zero_smul]
  -- the kernel of `Z` is nonzero, so the left kernel has dimension at least 2
  have h1 : Module.finrank K (LinearMap.ker Z.mulVecLin) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0] at hZy
    exact hy0 ((Submodule.mem_bot K).mp hZy)
  have h2 := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker Zᵀ.mulVecLin
  have hr : Module.finrank K (LinearMap.range Zᵀ.mulVecLin) =
      Module.finrank K (LinearMap.range Z.mulVecLin) := rank_transpose Z
  have hw0 : w ≠ 0 := fun h => hww (by rw [h, zero_dotProduct])
  have h4 : Module.finrank K (LinearMap.ker Zᵀ.mulVecLin) ≤ 1 := by
    refine (Submodule.finrank_mono fun u hu => ?_).trans (finrank_span_singleton (K := K) hw0).le
    have hu' := LinearMap.mem_ker.mp hu
    rw [mulVecLin_apply, mulVec_transpose] at hu'
    obtain ⟨c, rfl⟩ := hspan u hu'
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w)
  simp only [Module.finrank_fin_fun] at h2 h3
  omega

/-- **`p ∤ det (Zᵀ Z)`** if the annihilator of `Z` modulo `p` is spanned by an anisotropic vector.
-/
theorem not_dvd_det_gram {p n : ℕ} [Fact p.Prime] (Z : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (w : Fin (n + 1) → ZMod p) (hww : ∑ a, w a * w a ≠ 0)
    (hspan : ∀ u ∈ annihilatorP p Z, ∃ c : ZMod p, u = c • w) : ¬ (p : ℤ) ∣ (Zᵀ * Z).det := by
  intro h
  set f := Int.castRingHom (ZMod p)
  refine det_gram_ne_zero (Z.map f) w hww
      (fun u hu => hspan u (mem_annihilatorP.mpr fun j => ?_)) ?_
  · simpa [Matrix.vecMul, dotProduct, f] using congrFun hu j
  · have e : ((Z.map f)ᵀ * Z.map f).det = f (Zᵀ * Z).det := by
      rw [RingHom.map_det, ← transpose_map, ← Matrix.map_mul]; rfl
    rw [e, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h

theorem dot_self_two {m : ℕ} (w : Fin m → ZMod 2) : ∑ a, w a * w a = (weight w : ZMod 2) := by
  classical
  rw [weight, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases zmod2_cases (w a) with h | h <;> simp [h]

theorem dot_self_three {v : Fin 8 → ZMod 3} (hv : ∀ a, v a ≠ 0) : ∑ a, v a * v a ≠ 0 := by
  have h1 : ∀ a, v a * v a = 1 := fun a => by
    rcases zmod3_cases (v a) with h | h | h
    · exact absurd h (hv a)
    · rw [h, one_mul]
    · rw [h]; decide
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  decide

/-! ### Normalizing -/

/-- **A signed permutation of the rows** making the column sums `≡ 0 (mod 3)` and the sums of the
first seven rows even. -/
theorem normalize7 {n : ℕ} (Z : Matrix (Fin 8) (Fin n) ℤ) (w : Fin 8 → ZMod 2)
    (hw : w ∈ annihilator Z)
    (h7 : weight w = 7) (v : Fin 8 → ZMod 3) (hv : v ∈ annihilatorP 3 Z) (hfull : ∀ a, v a ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℤ), (∀ a, ε a * ε a = 1) ∧
      (∀ j, ((3 : ℕ) : ℤ) ∣ ∑ b, ε (σ.symm b) * Z (σ.symm b) j) ∧
      ∀ j, ((2 : ℕ) : ℤ) ∣ ∑ b, standardK 7 b * (ε (σ.symm b) * Z (σ.symm b) j) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_front (Finset.univ.filter fun a => w a ≠ 0)
  have hc : (Finset.univ.filter fun a => w a ≠ 0).card = 7 := h7
  rw [hc] at hσ
  let ε : Fin 8 → ℤ := fun a => if v a = 1 then 1 else -1
  refine ⟨σ, ε, fun a => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [ε]; split_ifs <;> norm_num
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Equiv.sum_comp σ]
    push_cast
    simp only [Equiv.symm_apply_apply]
    rw [← (mem_annihilatorP.mp hv) j]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ε]
    rcases vals_three v a with h | h | h
    · exact absurd h (hfull a)
    · simp [h]
    · have h1 : (-1 : ZMod 3) ≠ 1 := by decide
      simp [h, h1]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Equiv.sum_comp σ]
    push_cast
    simp only [Equiv.symm_apply_apply]
    rw [← (mem_annihilator.mp hw) j]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hk := hσ a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have he : ((ε a : ℤ) : ZMod 2) = 1 := by
      simp only [ε]; split_ifs <;> decide
    rcases zmod2_cases (w a) with h | h
    · have : ¬ (σ a : ℕ) < 7 := fun h' => hk.mp h' h
      simp [standardK, this, h]
    · have : (σ a : ℕ) < 7 := hk.mpr (by rw [h]; exact one_ne_zero)
      simp [standardK, this, h, he]

/-! ### The embeddings -/

/-- `A₂ ⊥ M` for a block `M` of size `k`. -/
def blockK {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin (2 + k)) (Fin (2 + k)) ℤ :=
  Matrix.of fun r s => Fin.addCases (m := 2) (n := k)
    (fun r' => Fin.addCases (m := 2) (n := k) (fun s' => gA2 r' s') (fun _ => 0) s)
    (fun r' => Fin.addCases (m := 2) (n := k) (fun _ => 0) (fun s' => M r' s') s) r

theorem blockK_apply {k n : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (W : Matrix (Fin (2 + k)) (Fin n) ℤ)
    (i j : Fin n) :
    (Wᵀ * blockK M * W) i j =
      ((Matrix.of fun (a : Fin 2) (l : Fin n) => W (Fin.castAdd k a) l)ᵀ * gA2 *
        Matrix.of fun (a : Fin 2) (l : Fin n) => W (Fin.castAdd k a) l) i j +
      ((Matrix.of fun (a : Fin k) (l : Fin n) => W (Fin.natAdd 2 a) l)ᵀ * M *
        Matrix.of fun (a : Fin k) (l : Fin n) => W (Fin.natAdd 2 a) l) i j := by
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_add, blockK,
    Fin.addCases_left,
    Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- `A₂ ⊥ (A₂ ⊥ I₇) ⊂ E₇g ⊥ I₇`: two orthogonal copies of `A₂` in `E₇g`. -/
def jA2A2 : Matrix (Fin 15) (Fin (2 + 9)) ℤ :=
  !![-2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; -2, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
    -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -4, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0; -3, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0; -2, 0, -1, 0, 0, 0,
    0, 0, 0, 0, 0;
    -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0,
        0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0,
        0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 1]

theorem jA2A2_gram : jA2A2ᵀ * gE7gI7 * jA2A2 = blockK gA2I7 := by decide +kernel

/-- `A₂ ⊥ (E₇g ⊥ I₁) ⊂ E₇g ⊥ I₇`: `A₂ ⊂ I₃`. -/
def jA2E7g : Matrix (Fin 15) (Fin (2 + 9)) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 1, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0;
    -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0]

theorem jA2E7g_gram : jA2E7g.transpose * gE7gI7 * jA2E7g = blockK gE7gI1 := by decide +kernel

/-- **Replacing the `I₈` part**: if `Zᵀ Z = Yᵀ G Y` and `A₂ ⊥ G ⊂ E₇g ⊥ I₇`, then `E₇g ⊥ I₇`
represents `S`. -/
theorem represents_of_blockK {n : ℕ} (S : GramLattice (Fin n)) (X : Matrix (Fin (2 + 8)) (Fin n) ℤ)
    (hX : Xᵀ * block 1 * X = S.gram) (G : Matrix (Fin 9) (Fin 9) ℤ)
    (F : Matrix (Fin 15) (Fin (2 + 9)) ℤ)
    (hF : Fᵀ * gE7gI7 * F = blockK G) (Y : Matrix (Fin 9) (Fin n) ℤ)
    (hY : Yᵀ * G * Y = (partI8 X)ᵀ * partI8 X) :
        (orthogonalSumFin gluedE7 (standardLattice 7)).Represents S := by
  set W : Matrix (Fin (2 + 9)) (Fin n) ℤ :=
    Matrix.of fun r j => Fin.addCases (m := 2) (n := 9) (fun a => X (Fin.castAdd 8 a) j)
        (fun a => Y a j) r
  refine ⟨F * W, ?_⟩
  calc (F * W)ᵀ * gE7gI7 * (F * W) = Wᵀ * (Fᵀ * gE7gI7 * F) * W := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = Wᵀ * blockK G * W := by rw [hF]
    _ = S.gram := by
      rw [← hX]
      ext i j
      rw [blockK_apply, block_apply]
      have e1 : (Matrix.of fun (a : Fin 2) (l : Fin n) => W (Fin.castAdd 9 a) l) =
          Matrix.of fun (a : Fin 2) (l : Fin n) => X (Fin.castAdd 8 a) l := by
        ext a l; simp [W]
      have e2 : (Matrix.of fun (a : Fin 9) (l : Fin n) => W (Fin.natAdd 2 a) l) = Y := by
        ext a l; simp [W]
      rw [e1, e2, hY, Matrix.mul_one]
      rfl

theorem gram_standardLattice8 : (standardLattice 8).gram = 1 := by
  ext i j; simp [standardLattice, diagonalLattice, Matrix.one_apply]

/-! ### The remaining case -/

/-- **The remaining case** (Oh, proof of Theorem 3.3). -/
theorem hardCase7 : HardCase7 := by
  rintro S X hX ⟨v, hv, hfull, hU3⟩ ⟨w, hw, h7, hU2⟩
  set Z := partI8 X
  have hd2 : ¬ ((2 : ℕ) : ℤ) ∣ (Zᵀ * Z).det := by
    refine not_dvd_det_gram Z w (by rw [dot_self_two, h7]; decide) fun u hu => ?_
    rcases hU2 u (mem_annihilator.mpr (mem_annihilatorP.mp hu)) with rfl | rfl
    · exact ⟨0, (zero_smul _ _).symm⟩
    · exact ⟨1, (one_smul _ _).symm⟩
  have hd3 : ¬ ((3 : ℕ) : ℤ) ∣ (Zᵀ * Z).det := by
    refine not_dvd_det_gram Z v (dot_self_three hfull) fun u hu => ?_
    rcases hU3 u hu with rfl | rfl | rfl
    · exact ⟨0, (zero_smul _ _).symm⟩
    · exact ⟨1, (one_smul _ _).symm⟩
    · exact ⟨-1, by rw [neg_smul, one_smul]⟩
  push_cast at hd2 hd3
  obtain ⟨σ, ε, hε, h3, h2⟩ := normalize7 Z w hw h7 v hv hfull
  push_cast at h3 h2
  set Z' : Matrix (Fin 8) (Fin 7) ℤ := Matrix.of fun b j => ε (σ.symm b) * Z (σ.symm b) j
  have hZZ : Z'ᵀ * Z' = Zᵀ * Z := gram_signPerm Z σ ε hε
  have hinj : ∀ y : Fin 7 → ℤ, Z *ᵥ y = 0 → y = 0 := by
    intro y hy
    by_contra hy0
    have h0 : (Zᵀ * Z).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy0, by rw [← mulVec_mulVec, hy, mulVec_zero]⟩
    exact hd2 (h0 ▸ dvd_zero 2)
  let T : GramLattice (Fin 7) :=
      ⟨Zᵀ * (standardLattice 8).gram * Z, GramLattice.posDef_pullback_int (standardLattice 8) hinj⟩
  have hT : T.gram = Zᵀ * Z := by
    show Zᵀ * (standardLattice 8).gram * Z = _
    rw [gram_standardLattice8, Matrix.mul_one]
  have hloc : ∀ p : ℕ, p.Prime → LocallyRepresents gA2I7 T.gram p := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [hT]
    by_cases hp2 : p = 2
    · subst hp2
      rw [← hZZ]
      exact locallyRepresents_two Z' (fun j => by simpa only [Z', of_apply] using h2 j)
          (by rwa [hZZ])
    by_cases hp3 : p = 3
    · subst hp3
      rw [← hZZ]
      exact locallyRepresents_three Z' (fun j => by simpa only [Z', of_apply] using h3 j)
          (by rwa [hZZ])
    exact (locallyRepresents_I8 p hp2 hp3).trans
        (locallyRepresents_of_eq Z (by rw [Matrix.mul_one]) p)
  rcases represents_A2I7_or_E7gI1 T hloc with ⟨Y, hY⟩ | ⟨Y, hY⟩
  · exact represents_of_blockK S X hX gA2I7 jA2A2 jA2A2_gram Y (hY.trans hT)
  · exact represents_of_blockK S X hX gE7gI1 jA2E7g jA2E7g_gram Y (hY.trans hT)

/-- **`E₇g ⊥ I₇` is 7-universal** (Oh, Theorem 3.3). -/
theorem isUniversal_E7gI7 : (orthogonalSumFin gluedE7 (standardLattice 7)).IsUniversal 7 :=
  isUniversal_E7gI7_of hardCase7

end KimKimOh.Classification.Sufficiency7
