import KimKimOh.Genus.E8A2.Defs
import KimKimOh.Genus.KimOh9
import KimKimOh.Genus.ClassNumberOneN.I5A2
import QuadFormsKB.Literature.OMeara.Sec106Rank13Aut

/-!
# `|Aut(E₈ ⊥ A₂)| = |W(E₈)| · |Aut(A₂)| = 8360755200`

Every automorphism of `E₈ ⊥ A₂` is block diagonal, so `Aut(E₈ ⊥ A₂) ≅ Aut(E₈) × Aut(A₂)` and
`|Aut(E₈ ⊥ A₂)| = 696729600 · 12`.

**Proves**
* `card_aut_blockMatrix`: for Gram matrices `P`, `D`, if every automorphism of `P ⊥ D` has vanishing
  off-diagonal blocks, then `|Aut(P ⊥ D)| = |Aut(P)| · |Aut(D)|` (the model is
  `ConwaySloane.Mass.card_aut_sumI`).
* `EA_zero`, `AE_zero`: the off-diagonal blocks of an automorphism of `E₈ ⊥ A₂` vanish. The
  vectors `v₁ = (0, 1, 2)`, `v₂ = (0, 2, 1)` (in `E₈ ⊕ A₂` coordinates) have norm `6` and pair
  into `3ℤ` with the whole lattice; so does their image `w` under an automorphism. As `E₈` is
  unimodular, the `E₈`-part of `w` lies in `3E₈`, and has norm `≤ 6 < 9`, so it vanishes. The
  `A₂`-coordinates of `v₁, v₂` span a sublattice of finite index, so the `E₈ × A₂` block of the
  automorphism vanishes; the `A₂ × E₈` block vanishes by the same argument applied to the
  inverse.
* `card_aut_gE8A2`: `|Aut(E₈ ⊥ A₂)| = 8360755200`.
-/

open Matrix QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.LocalDensity QuadFormsKB.ConwaySloane.Mass
open QuadFormsKB.Tamagawa.Frames (blockMat blockMat_inj blockMat_one blockMat_transpose
  blockMat_castAdd_castAdd blockMat_castAdd_natAdd blockMat_natAdd_castAdd blockMat_natAdd_natAdd)

namespace KimKimOh.E8A2

open KimOh9

/-! ### Block diagonal automorphisms -/

section Block

variable {n r : ℕ}

/-- The block diagonal element `h ⊕ k` of `GL_{n+r}(ℤ)`. -/
def autDiagonal (h : GL (Fin n) ℤ) (k : GL (Fin r) ℤ) : GL (Fin (n + r)) ℤ where
  val := blockMat h.val 0 0 k.val
  inv := blockMat (h⁻¹).val 0 0 (k⁻¹).val
  val_inv := by rw [blockMat_diag_mul, Units.mul_inv, Units.mul_inv]; exact blockMat_one
  inv_val := by rw [blockMat_diag_mul, Units.inv_mul, Units.inv_mul]; exact blockMat_one

theorem autDiagonal_mem {P : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (Fin r) (Fin r) ℤ}
    {h : GL (Fin n) ℤ} {k : GL (Fin r) ℤ} (hh : h ∈ Aut (ofMatrixZ P))
    (hk : k ∈ Aut (ofMatrixZ D)) :
    autDiagonal h k ∈ Aut (ofMatrixZ (blockMat P 0 0 D)) := by
  rw [mem_Aut_iff] at hh hk ⊢
  intro x
  rw [eval_ofMatrixZ, eval_ofMatrixZ, dot_blockMat, dot_blockMat]
  have e1 : (fun a => ((autDiagonal h k).val *ᵥ x) (Fin.castAdd r a)) =
      h.val *ᵥ (fun a => x (Fin.castAdd r a)) :=
    funext fun a => blockMat_mulVec_castAdd _ _ _ _
  have e2 : (fun b => ((autDiagonal h k).val *ᵥ x) (Fin.natAdd n b)) =
      k.val *ᵥ (fun b => x (Fin.natAdd n b)) :=
    funext fun b => blockMat_mulVec_natAdd _ _ _ _
  rw [e1, e2]
  have h1 := hh (fun a => x (Fin.castAdd r a))
  have h2 := hk (fun b => x (Fin.natAdd n b))
  rw [eval_ofMatrixZ, eval_ofMatrixZ] at h1 h2
  rw [h1, h2]

/-- The map `Aut(P) × Aut(D) → Aut(P ⊥ D)`. -/
def autMap2 (P : Matrix (Fin n) (Fin n) ℤ) (D : Matrix (Fin r) (Fin r) ℤ) :
    Aut (ofMatrixZ P) × Aut (ofMatrixZ D) → Aut (ofMatrixZ (blockMat P 0 0 D)) :=
  fun p => ⟨autDiagonal p.1.1 p.2.1, autDiagonal_mem p.1.2 p.2.2⟩

theorem autMap2_injective (P : Matrix (Fin n) (Fin n) ℤ) (D : Matrix (Fin r) (Fin r) ℤ) :
    Function.Injective (autMap2 P D) := by
  rintro ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ ⟨⟨h', hh'⟩, ⟨k', hk'⟩⟩ heq
  have h1 : (autDiagonal h k).val = (autDiagonal h' k').val :=
    congrArg (fun p : Aut (ofMatrixZ (blockMat P 0 0 D)) => p.1.val) heq
  obtain ⟨e1, -, -, e2⟩ := blockMat_inj h1
  have e3 : h = h' := Units.ext e1
  have e4 : k = k' := Units.ext e2
  subst e3 e4
  rfl

/-- The upper left block. -/
def blockE (g : Matrix (Fin (n + r)) (Fin (n + r)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun (a c : Fin n) => g (Fin.castAdd r a) (Fin.castAdd r c)

/-- The lower right block. -/
def blockA (g : Matrix (Fin (n + r)) (Fin (n + r)) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun (a c : Fin r) => g (Fin.natAdd n a) (Fin.natAdd n c)

/-- The off-diagonal blocks of `g` vanish. -/
def OffZero (g : Matrix (Fin (n + r)) (Fin (n + r)) ℤ) : Prop :=
  (∀ a b, g (Fin.castAdd r a) (Fin.natAdd n b) = 0) ∧ ∀ a b,
      g (Fin.natAdd n b) (Fin.castAdd r a) = 0

theorem eq_blockMatrix {g : Matrix (Fin (n + r)) (Fin (n + r)) ℤ} (hg : OffZero g) :
    g = blockMat (blockE g) 0 0 (blockA g) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (fun c => ?_) (fun d => ?_) j <;>
    simp [blockE, blockA, hg.1, hg.2]

theorem append_castAdd (x : Fin n → ℤ) (u : Fin r → ℤ) :
    (fun a => (Fin.append x u : Fin (n + r) → ℤ) (Fin.castAdd r a)) = x :=
  funext fun a => Fin.append_left x u a

theorem form_split {P : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (Fin r) (Fin r) ℤ}
    {g : GL (Fin (n + r)) ℤ} (hg : g ∈ Aut (ofMatrixZ (blockMat P 0 0 D)))
    {E : Matrix (Fin n) (Fin n) ℤ} {F : Matrix (Fin r) (Fin r) ℤ} (hb : g.val = blockMat E 0 0 F)
    (x : Fin n → ℤ) (u : Fin r → ℤ) :
    (E *ᵥ x) ⬝ᵥ (P *ᵥ (E *ᵥ x)) + (F *ᵥ u) ⬝ᵥ (D *ᵥ (F *ᵥ u)) =
      x ⬝ᵥ (P *ᵥ x) + u ⬝ᵥ (D *ᵥ u) := by
  have h := hg (Fin.append x u)
  rw [eval_ofMatrixZ, eval_ofMatrixZ, dot_blockMat, dot_blockMat] at h
  have e1 : (fun a => (g.val *ᵥ Fin.append x u) (Fin.castAdd r a)) = E *ᵥ x := by
    funext a; rw [hb, blockMat_mulVec_castAdd]; simp
  have e2 : (fun b => (g.val *ᵥ Fin.append x u) (Fin.natAdd n b)) = F *ᵥ u := by
    funext b; rw [hb, blockMat_mulVec_natAdd]; simp
  have e3 : (fun a => (Fin.append x u : Fin (n + r) → ℤ) (Fin.castAdd r a)) = x := by
    funext a; simp
  have e4 : (fun b => (Fin.append x u : Fin (n + r) → ℤ) (Fin.natAdd n b)) = u := by
    funext b; simp
  rwa [e1, e2, e3, e4] at h

theorem autMap2_surjective {P : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (Fin r) (Fin r) ℤ}
    (hoff : ∀ g : GL (Fin (n + r)) ℤ, g ∈ Aut (ofMatrixZ (blockMat P 0 0 D)) → OffZero g.val) :
    Function.Surjective (autMap2 P D) := by
  rintro ⟨g, hg⟩
  have hgi : g⁻¹ ∈ Aut (ofMatrixZ (blockMat P 0 0 D)) := inv_mem hg
  have hb := eq_blockMatrix (hoff g hg)
  have hbi := eq_blockMatrix (hoff _ hgi)
  have hm1 : blockMat (blockE g.val * blockE (g⁻¹).val) 0 0 (blockA g.val * blockA (g⁻¹).val) =
      blockMat 1 0 0 1 := by
    rw [← blockMat_diag_mul, ← hb, ← hbi, blockMat_one]; exact g.mul_inv
  have hm2 : blockMat (blockE (g⁻¹).val * blockE g.val) 0 0 (blockA (g⁻¹).val * blockA g.val) =
      blockMat 1 0 0 1 := by
    rw [← blockMat_diag_mul, ← hb, ← hbi, blockMat_one]; exact g.inv_mul
  obtain ⟨e1, -, -, e2⟩ := blockMat_inj hm1
  obtain ⟨e3, -, -, e4⟩ := blockMat_inj hm2
  let hE : GL (Fin n) ℤ := ⟨blockE g.val, blockE (g⁻¹).val, e1, e3⟩
  let hA : GL (Fin r) ℤ := ⟨blockA g.val, blockA (g⁻¹).val, e2, e4⟩
  have memE : hE ∈ Aut (ofMatrixZ P) := by
    rw [mem_Aut_iff]
    intro x
    have := form_split hg hb x 0
    simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero] at this
    rw [eval_ofMatrixZ, eval_ofMatrixZ]
    exact this
  have memA : hA ∈ Aut (ofMatrixZ D) := by
    rw [mem_Aut_iff]
    intro u
    have := form_split hg hb 0 u
    simp only [Matrix.mulVec_zero, zero_dotProduct, zero_add] at this
    rw [eval_ofMatrixZ, eval_ofMatrixZ]
    exact this
  refine ⟨(⟨hE, memE⟩, ⟨hA, memA⟩), ?_⟩
  apply Subtype.ext
  apply Units.ext
  exact hb.symm

/-- **`|Aut(P ⊥ D)| = |Aut(P)| · |Aut(D)|`** when every automorphism of `P ⊥ D` is block
diagonal. -/
theorem card_aut_blockMatrix {P : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (Fin r) (Fin r) ℤ}
    (hoff : ∀ g : GL (Fin (n + r)) ℤ, g ∈ Aut (ofMatrixZ (blockMat P 0 0 D)) → OffZero g.val) :
    Nat.card (Aut (ofMatrixZ (blockMat P 0 0 D))) =
      Nat.card (Aut (ofMatrixZ P)) * Nat.card (Aut (ofMatrixZ D)) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective (autMap2 P D)
    ⟨autMap2_injective P D, autMap2_surjective hoff⟩)).symm

end Block

/-! ### Automorphisms of `E₈ ⊥ A₂` are block diagonal -/

/-- `E₈ ⊥ A₂` as a block matrix. -/
def gBlock : Matrix (Fin (8 + 2)) (Fin (8 + 2)) ℤ := blockMat G 0 0 gA2

theorem gE8A2_eq : gE8A2 = gBlock := by
  have h : ∀ i j : Fin (8 + 2), gE8A2 i j = gBlock i j := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      refine Fin.addCases (fun c => ?_) (fun d => ?_) j <;>
      simp only [gBlock, blockMat_castAdd_castAdd, blockMat_castAdd_natAdd, blockMat_natAdd_castAdd,
        blockMat_natAdd_natAdd]
    · fin_cases a <;> fin_cases c <;> rfl
    · fin_cases a <;> fin_cases d <;> rfl
    · fin_cases b <;> fin_cases c <;> rfl
    · fin_cases b <;> fin_cases d <;> rfl
  exact Matrix.ext h

theorem gBlock_transpose : gBlockᵀ = gBlock := by
  rw [gBlock, blockMat_transpose]
  have h1 : Gᵀ = G := by decide
  have h2 : gA2ᵀ = gA2 := by decide
  rw [h1, h2]; simp only [transpose_zero]

theorem posDefGram_G : PosDefGram G := e8Data_G ▸ QuadFormsKB.Lattices.e8Data.posDefGram_G

/-- The inverse of `G` (`E₈` is unimodular). -/
def Ginv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
    10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4;
    4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2]

theorem G_mul_Ginv : G * Ginv = 1 := by decide

theorem dot_gBlock (x y : Fin (8 + 2) → ℤ) :
    x ⬝ᵥ (gBlock *ᵥ y) = (fun a => x (Fin.castAdd 2 a)) ⬝ᵥ (G *ᵥ fun a => y (Fin.castAdd 2 a)) +
      (x (Fin.natAdd 8 0) * (2 * y (Fin.natAdd 8 0) - y (Fin.natAdd 8 1)) +
        x (Fin.natAdd 8 1) * (2 * y (Fin.natAdd 8 1) - y (Fin.natAdd 8 0))) := by
  rw [gBlock, dot_blockMat]
  congr 1
  simp [gA2, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem qA_nonneg (s t : ℤ) : 0 ≤ s * (2 * s - t) + t * (2 * t - s) := by
  nlinarith [sq_nonneg (s - t), sq_nonneg s, sq_nonneg t]

theorem norm_inv {g : GL (Fin (8 + 2)) ℤ} (hg : g ∈ Aut (ofMatrixZ gBlock)) (x : Fin (8 + 2) → ℤ) :
    (g.val *ᵥ x) ⬝ᵥ (gBlock *ᵥ (g.val *ᵥ x)) = x ⬝ᵥ (gBlock *ᵥ x) := by
  have := hg x
  rwa [eval_ofMatrixZ, eval_ofMatrixZ] at this

theorem bil_inv {g : GL (Fin (8 + 2)) ℤ} (hg : g ∈ Aut (ofMatrixZ gBlock)) (x y : Fin (8 + 2) → ℤ) :
    (g.val *ᵥ x) ⬝ᵥ (gBlock *ᵥ (g.val *ᵥ y)) = x ⬝ᵥ (gBlock *ᵥ y) :=
  bil_of_norm gBlock_transpose (norm_inv hg) x y

theorem mulVec_inv (g : GL (Fin (8 + 2)) ℤ) (y : Fin (8 + 2) → ℤ) :
    g.val *ᵥ ((g⁻¹).val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

/-- The image under an automorphism of a vector of norm `6` pairing into `3ℤ` with the lattice has
vanishing `E₈`-part. -/
theorem E_part_zero {g : GL (Fin (8 + 2)) ℤ} (hg : g ∈ Aut (ofMatrixZ gBlock)) (v : Fin (8 + 2) → ℤ)
    (hv3 : ∀ z, 3 ∣ v ⬝ᵥ (gBlock *ᵥ z)) (hv6 : v ⬝ᵥ (gBlock *ᵥ v) = 6) (a : Fin 8) :
    (g.val *ᵥ v) (Fin.castAdd 2 a) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = g.val *ᵥ v := ⟨_, rfl⟩
  rw [← hw]
  have h3 : ∀ y, 3 ∣ w ⬝ᵥ (gBlock *ᵥ y) := by
    intro y
    rw [← mulVec_inv g y, hw, bil_inv hg]
    exact hv3 _
  have hE3 : ∀ c, 3 ∣ w (Fin.castAdd 2 c) := by
    intro c
    have h := h3 (Fin.append (Ginv *ᵥ Pi.single c 1) 0)
    rw [dot_gBlock] at h
    have e1 : (fun a => (Fin.append (Ginv *ᵥ Pi.single c 1) 0 : Fin (8 + 2) → ℤ) (Fin.castAdd 2 a))
        = Ginv *ᵥ Pi.single c 1 := by
      funext a; simp
    have e2 : ∀ i : Fin 2, (Fin.append (Ginv *ᵥ Pi.single c 1) 0 : Fin (8 + 2) → ℤ)
        (Fin.natAdd 8 i) = 0 := fun i => by simp
    rw [e1, e2, e2, Matrix.mulVec_mulVec, G_mul_Ginv, Matrix.one_mulVec, dotProduct_single,
      mul_one] at h
    simpa using h
  choose e he using hE3
  have hwE : (fun c => w (Fin.castAdd 2 c)) = (3 : ℤ) • e := funext fun c => by simp [he]
  have hn : w ⬝ᵥ (gBlock *ᵥ w) = 6 := by rw [hw, norm_inv hg, hv6]
  rw [dot_gBlock, hwE, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at hn
  have hA := qA_nonneg (w (Fin.natAdd 8 0)) (w (Fin.natAdd 8 1))
  have hG := posDefGram_G.nonneg_int e
  have hN : e ⬝ᵥ (G *ᵥ e) = 0 := by
    generalize w (Fin.natAdd 8 0) * (2 * w (Fin.natAdd 8 0) - w (Fin.natAdd 8 1)) +
      w (Fin.natAdd 8 1) * (2 * w (Fin.natAdd 8 1) - w (Fin.natAdd 8 0)) = q at hn hA
    omega
  have he0 : e = 0 := by
    by_contra hne
    have := posDefGram_G.pos_int hne
    omega
  rw [he a, he0]
  simp

theorem EA_zero {g : GL (Fin (8 + 2)) ℤ} (hg : g ∈ Aut (ofMatrixZ gBlock)) (a : Fin 8) (b : Fin 2) :
    g.val (Fin.castAdd 2 a) (Fin.natAdd 8 b) = 0 := by
  have hdot : ∀ (s t : ℤ) (z : Fin (8 + 2) → ℤ),
      (Fin.append 0 ![s, t] : Fin (8 + 2) → ℤ) ⬝ᵥ (gBlock *ᵥ z) =
        s * (2 * z (Fin.natAdd 8 0) - z (Fin.natAdd 8 1)) +
          t * (2 * z (Fin.natAdd 8 1) - z (Fin.natAdd 8 0)) := by
    intro s t z
    rw [dot_gBlock, append_castAdd, zero_dotProduct, zero_add, Fin.append_right, Fin.append_right]
    rfl
  have hcol : ∀ s t : ℤ, (g.val *ᵥ Fin.append 0 ![s, t]) (Fin.castAdd 2 a) =
      g.val (Fin.castAdd 2 a) (Fin.natAdd 8 0) * s +
      g.val (Fin.castAdd 2 a) (Fin.natAdd 8 1) * t := by
    intro s t
    rw [mulVec, dotProduct, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, Fin.sum_univ_two]
    rfl
  have h1 := E_part_zero hg (Fin.append 0 ![1, 2])
    (fun z => by rw [hdot]; exact ⟨z (Fin.natAdd 8 1), by ring⟩)
    (by rw [hdot, Fin.append_right, Fin.append_right]; rfl) a
  have h2 := E_part_zero hg (Fin.append 0 ![2, 1])
    (fun z => by rw [hdot]; exact ⟨z (Fin.natAdd 8 0), by ring⟩)
    (by rw [hdot, Fin.append_right, Fin.append_right]; rfl) a
  rw [hcol] at h1 h2
  have h0 : g.val (Fin.castAdd 2 a) (Fin.natAdd 8 0) = 0 := by omega
  have h1' : g.val (Fin.castAdd 2 a) (Fin.natAdd 8 1) = 0 := by omega
  fin_cases b
  exacts [h0, h1']

theorem AE_zero {g : GL (Fin (8 + 2)) ℤ} (hg : g ∈ Aut (ofMatrixZ gBlock)) (a : Fin 8) (b : Fin 2) :
    g.val (Fin.natAdd 8 b) (Fin.castAdd 2 a) = 0 := by
  have hgi : g⁻¹ ∈ Aut (ofMatrixZ gBlock) := inv_mem hg
  have hcolE : ∀ b' : Fin 2,
      (fun c => ((g⁻¹).val *ᵥ Pi.single (Fin.natAdd 8 b') 1) (Fin.castAdd 2 c)) = 0 := by
    intro b'
    funext c
    rw [Matrix.mulVec_single_one]
    exact EA_zero hgi c b'
  have hxA : ∀ i : Fin 2, (Pi.single (Fin.castAdd 2 a) 1 : Fin (8 + 2) → ℤ) (Fin.natAdd 8 i) = 0 :=
    fun i => Pi.single_eq_of_ne (castAdd_ne_natAdd a i).symm 1
  have key : ∀ b' : Fin 2, (g.val *ᵥ Pi.single (Fin.castAdd 2 a) 1) ⬝ᵥ
      (gBlock *ᵥ Pi.single (Fin.natAdd 8 b') 1) = 0 := by
    intro b'
    rw [← mulVec_inv g (Pi.single (Fin.natAdd 8 b') 1), bil_inv hg, dot_gBlock, hcolE,
      Matrix.mulVec_zero, dotProduct_zero, zero_add, hxA, hxA]
    ring
  have hcol : ∀ i : Fin 2, (g.val *ᵥ Pi.single (Fin.castAdd 2 a) 1) (Fin.natAdd 8 i) =
      g.val (Fin.natAdd 8 i) (Fin.castAdd 2 a) := fun i => by
    rw [Matrix.mulVec_single_one]; rfl
  have hy : ∀ b' : Fin 2,
      (fun c => (Pi.single (Fin.natAdd 8 b') 1 : Fin (8 + 2) → ℤ) (Fin.castAdd 2 c)) = 0 :=
    fun b' => funext fun c => Pi.single_eq_of_ne (castAdd_ne_natAdd c b') 1
  have k0 := key 0
  have k1 := key 1
  rw [dot_gBlock, hy, Matrix.mulVec_zero, dotProduct_zero, zero_add, hcol, hcol] at k0 k1
  have n01 : (Fin.natAdd 8 (1 : Fin 2) : Fin (8 + 2)) ≠ Fin.natAdd 8 0 := by decide
  simp only [Pi.single_eq_same] at k0 k1
  rw [Pi.single_eq_of_ne n01] at k0
  rw [Pi.single_eq_of_ne n01.symm] at k1
  have h0 : g.val (Fin.natAdd 8 0) (Fin.castAdd 2 a) = 0 := by omega
  have h1 : g.val (Fin.natAdd 8 1) (Fin.castAdd 2 a) = 0 := by omega
  fin_cases b
  exacts [h0, h1]

/-! ### The order -/

theorem card_aut_G : Nat.card (Aut (ofMatrixZ G)) = 696729600 := by
  rw [← e8Data_G]; exact QuadFormsKB.Lattices.card_aut_e8

theorem card_aut_gA2 : Nat.card (Aut (ofMatrixZ gA2)) = 12 := Cores.cA2.card_aut_A

/-- **`|Aut(E₈ ⊥ A₂)| = 8360755200`** `= |W(E₈)| · |Aut(A₂)| = 696729600 · 12`. -/
theorem card_aut_gE8A2 : Nat.card (Aut (ofMatrixZ gE8A2)) = 8360755200 := by
  rw [gE8A2_eq, gBlock, card_aut_blockMatrix (fun g hg => ⟨EA_zero hg, fun a b => AE_zero hg a b⟩),
    card_aut_G, card_aut_gA2]

end KimKimOh.E8A2
