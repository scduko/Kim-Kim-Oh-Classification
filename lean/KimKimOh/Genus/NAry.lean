import KimKimOh.Genus.OddNormalForm

/-!
# Splitting off a unit from an `n`-ary form

Generic in the rank: `orthogonalSumFin1 a B = ⟨a⟩ ⊥ B`, orthogonal sums of local representations
(`orthogonal1`), and the change of basis `oddS T` with `(oddS T)ᵀ T (oddS T) = ⟨a⟩ ⊥ a·reduced T`,
`a = T₀₀`, `det (oddS T) = aⁿ` (`oddS_conj`, `oddS_det`). Permutations of the coordinates are exact
equivalences (`locallyRepresents_perm`).
-/

open Matrix

namespace KimKimOh.NAry

open Local LocalRank3

variable {n m : ℕ}

/-- `⟨a⟩ ⊥ B`. -/
def orthogonalSumFin1 (a : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => B i' j') j) i

@[simp] theorem orthogonalSumFin1_zero_zero (a : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    orthogonalSumFin1 a B 0 0 = a := rfl
@[simp] theorem orthogonalSumFin1_zero_succ (a : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    orthogonalSumFin1 a B 0 j.succ = 0 := rfl
@[simp] theorem orthogonalSumFin1_succ_zero (a : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    orthogonalSumFin1 a B i.succ 0 = 0 := rfl
@[simp] theorem orthogonalSumFin1_succ_succ (a : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    orthogonalSumFin1 a B i.succ j.succ = B i j := rfl

@[simp] theorem orthogonalSumFin1_zero_one (a : ℤ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    orthogonalSumFin1 a B 0 1 = 0 := rfl
@[simp] theorem orthogonalSumFin1_one_zero (a : ℤ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    orthogonalSumFin1 a B 1 0 = 0 := rfl
@[simp] theorem orthogonalSumFin1_one_one (a : ℤ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    orthogonalSumFin1 a B 1 1 = B 0 0 := rfl
@[simp] theorem orthogonalSumFin1_one_succ (a : ℤ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin n) :
    orthogonalSumFin1 a B 1 j.succ.succ = B 0 j.succ := rfl
@[simp] theorem orthogonalSumFin1_succ_one (a : ℤ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i : Fin n) :
    orthogonalSumFin1 a B i.succ.succ 1 = B i.succ 0 := rfl

theorem orthogonalSumFin1_transpose (a : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    (orthogonalSumFin1 a B)ᵀ = orthogonalSumFin1 a Bᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> simp

theorem orthogonalSumFin1_det (a : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) : (orthogonalSumFin1 a B).det =
    a * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Matrix.submatrix]
  exact Or.inl rfl

/-- `x ⊕ Y`, the block-diagonal matrix carrying `⟨c⟩ ⊥ B₀` to `⟨a⟩ ⊥ B`. -/
def orthogonalSumFinX (x : ℤ) (Y : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => Fin.cases (Fin.cases x (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => Y i' j') j) i

@[simp] theorem orthogonalSumFinX_zero_zero (x : ℤ) (Y : Matrix (Fin m) (Fin n) ℤ) :
    orthogonalSumFinX x Y 0 0 = x := rfl
@[simp] theorem orthogonalSumFinX_zero_succ (x : ℤ) (Y : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    orthogonalSumFinX x Y 0 j.succ = 0 := rfl
@[simp] theorem orthogonalSumFinX_succ_zero (x : ℤ) (Y : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    orthogonalSumFinX x Y i.succ 0 = 0 := rfl
@[simp] theorem orthogonalSumFinX_succ_succ (x : ℤ) (Y : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) :
    orthogonalSumFinX x Y i.succ j.succ = Y i j := rfl

theorem orthogonalSumFinX_conj (x c : ℤ) (Y : Matrix (Fin m) (Fin n) ℤ)
    (B₀ : Matrix (Fin m) (Fin m) ℤ) :
    (orthogonalSumFinX x Y)ᵀ * orthogonalSumFin1 c B₀ * orthogonalSumFinX x Y =
    orthogonalSumFin1 (x * c * x) (Yᵀ * B₀ * Y) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]

/-- **Orthogonal sums** `⟨c⟩ ⊥ B₀` of local representations. -/
theorem orthogonal1 {p : ℕ} {c a : ℤ} {B₀ : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : LocallyRepresents !![c] !![a] p) (h₂ : LocallyRepresents B₀ B p) :
    LocallyRepresents (orthogonalSumFin1 c B₀) (orthogonalSumFin1 a B) p := by
  intro k
  obtain ⟨U, hU⟩ := h₁ k
  obtain ⟨V, hV⟩ := h₂ k
  refine ⟨orthogonalSumFinX (U 0 0) V, fun i j => ?_⟩
  rw [orthogonalSumFinX_conj]
  have hu := hU 0 0
  simp [Matrix.mul_apply] at hu
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hu
  · simp
  · simp
  · simpa using hV i' j'

/-- The reduced form `a T_{i+1, j+1} - T_{0, i+1} T_{0, j+1}`. -/
def reduced (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => T 0 0 * T i.succ j.succ - T 0 i.succ * T 0 j.succ

/-- The change of basis splitting off `⟨T₀₀⟩`: `e₀ ↦ e₀`, `eⱼ ↦ T₀₀ eⱼ - T₀ⱼ e₀`. -/
def oddS (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun j' => -T 0 j'.succ) j)
    (fun i' => Fin.cases 0 (fun j' => if i' = j' then T 0 0 else 0) j) i

@[simp] theorem oddS_zero_zero (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : oddS T 0 0 = 1 := rfl
@[simp] theorem oddS_zero_succ (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin n) :
    oddS T 0 j.succ = -T 0 j.succ := rfl
@[simp] theorem oddS_succ_zero (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i : Fin n) :
    oddS T i.succ 0 = 0 := rfl
@[simp] theorem oddS_succ_succ (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i j : Fin n) :
    oddS T i.succ j.succ = if i = j then T 0 0 else 0 := rfl

@[simp] theorem reduced_apply (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i j : Fin n) :
    reduced T i j = T 0 0 * T i.succ j.succ - T 0 i.succ * T 0 j.succ := rfl

theorem oddS_conj (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hT : Tᵀ = T) :
    (oddS T)ᵀ * T * oddS T = orthogonalSumFin1 (T 0 0)
    (Matrix.of fun i j => T 0 0 * reduced T i j) := by
  have hs0 (i : Fin (n + 1)) : T i 0 = T 0 i := by simpa using congrFun (congrFun hT 0) i
  have hs (i j : Fin n) : T j.succ i.succ = T i.succ j.succ := by
    simpa using congrFun (congrFun hT i.succ) j.succ
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, ite_mul,
        mul_ite, hs0] <;> ring

theorem oddS_det (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : (oddS T).det = T 0 0 ^ n := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Fin.prod_univ_succ, Finset.prod_const]
  · intro i j hij
    cases i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        have : i' ≠ j' := fun h => by subst h; exact lt_irrefl _ hij
        simp [this]

/-- **Permuting the coordinates** is an exact equivalence. -/
theorem locallyRepresents_perm {p : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n)) :
    LocallyRepresents (T.submatrix σ σ) T p := by
  refine locallyRepresents_of_eq (Matrix.of fun k i => if σ k = i then (1 : ℤ) else 0) ?_ p
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  have key (x : Fin n) (f : Fin n → ℤ) : (∑ b, if σ b = x then f b else 0) = f (σ.symm x) := by
    rw [Finset.sum_eq_single (σ.symm x)]
    · simp
    · intro b _ hb
      have : σ b ≠ x := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · simp
  simp_rw [key]
  simp

/-! ### Splitting off a block -/

/-- `E ⊥ B` for a binary block `E`. -/
def orthogonalSumFin2 (E : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Matrix.of fun i j => Fin.cases
    (Fin.cases (E 0 0) (fun j' => Fin.cases (E 0 1) (fun _ => 0) j') j)
    (fun i' => Fin.cases
      (Fin.cases (E 1 0) (fun j' => Fin.cases (E 1 1) (fun _ => 0) j') j)
      (fun i'' => Fin.cases 0 (fun j' => Fin.cases 0 (fun j'' => B i'' j'') j') j) i') i

section orthogonalSumFin2
variable (E : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
@[simp] theorem orthogonalSumFin2_00 : orthogonalSumFin2 E B 0 0 = E 0 0 := rfl
@[simp] theorem orthogonalSumFin2_01 : orthogonalSumFin2 E B 0 (0 : Fin (n + 1)).succ = E 0 1 := rfl
@[simp] theorem orthogonalSumFin2_10 : orthogonalSumFin2 E B (0 : Fin (n + 1)).succ 0 = E 1 0 := rfl
@[simp] theorem orthogonalSumFin2_11 : orthogonalSumFin2 E B (0 : Fin (n + 1)).succ
    (0 : Fin (n + 1)).succ = E 1 1 := rfl
@[simp] theorem orthogonalSumFin2_0s : orthogonalSumFin2 E B 0 j.succ.succ = 0 := rfl
@[simp] theorem orthogonalSumFin2_1s : orthogonalSumFin2 E B (0 : Fin (n + 1)).succ
    j.succ.succ = 0 := rfl
@[simp] theorem orthogonalSumFin2_s0 : orthogonalSumFin2 E B i.succ.succ 0 = 0 := rfl
@[simp] theorem orthogonalSumFin2_s1 : orthogonalSumFin2 E B i.succ.succ
    (0 : Fin (n + 1)).succ = 0 := rfl
@[simp] theorem orthogonalSumFin2_ss : orthogonalSumFin2 E B i.succ.succ j.succ.succ = B i j := rfl
@[simp] theorem orthogonalSumFin2_01' : orthogonalSumFin2 E B 0 1 = E 0 1 := rfl
@[simp] theorem orthogonalSumFin2_10' : orthogonalSumFin2 E B 1 0 = E 1 0 := rfl
@[simp] theorem orthogonalSumFin2_11' : orthogonalSumFin2 E B 1 1 = E 1 1 := rfl
@[simp] theorem orthogonalSumFin2_1s' : orthogonalSumFin2 E B 1 j.succ.succ = 0 := rfl
@[simp] theorem orthogonalSumFin2_s1' : orthogonalSumFin2 E B i.succ.succ 1 = 0 := rfl
end orthogonalSumFin2

/-- `Y₂ ⊕ Y`. -/
def orthogonalSumFinX2 (Y₂ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (m + 2)) (Fin (n + 2)) ℤ :=
  Matrix.of fun i j => Fin.cases
    (Fin.cases (Y₂ 0 0) (fun j' => Fin.cases (Y₂ 0 1) (fun _ => 0) j') j)
    (fun i' => Fin.cases
      (Fin.cases (Y₂ 1 0) (fun j' => Fin.cases (Y₂ 1 1) (fun _ => 0) j') j)
      (fun i'' => Fin.cases 0 (fun j' => Fin.cases 0 (fun j'' => Y i'' j'') j') j) i') i

section orthogonalSumFinX2
variable (Y₂ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n)
@[simp] theorem orthogonalSumFinX2_00 : orthogonalSumFinX2 Y₂ Y 0 0 = Y₂ 0 0 := rfl
@[simp] theorem orthogonalSumFinX2_01 : orthogonalSumFinX2 Y₂ Y 0
    (0 : Fin (n + 1)).succ = Y₂ 0 1 := rfl
@[simp] theorem orthogonalSumFinX2_10 : orthogonalSumFinX2 Y₂ Y (0 : Fin (m + 1)).succ
    0 = Y₂ 1 0 := rfl
@[simp] theorem orthogonalSumFinX2_11 : orthogonalSumFinX2 Y₂ Y (0 : Fin (m + 1)).succ
    (0 : Fin (n + 1)).succ = Y₂ 1 1 := rfl
@[simp] theorem orthogonalSumFinX2_0s : orthogonalSumFinX2 Y₂ Y 0 j.succ.succ = 0 := rfl
@[simp] theorem orthogonalSumFinX2_1s : orthogonalSumFinX2 Y₂ Y (0 : Fin (m + 1)).succ
    j.succ.succ = 0 := rfl
@[simp] theorem orthogonalSumFinX2_s0 : orthogonalSumFinX2 Y₂ Y i.succ.succ 0 = 0 := rfl
@[simp] theorem orthogonalSumFinX2_s1 : orthogonalSumFinX2 Y₂ Y i.succ.succ
    (0 : Fin (n + 1)).succ = 0 := rfl
@[simp] theorem orthogonalSumFinX2_ss : orthogonalSumFinX2 Y₂ Y i.succ.succ
    j.succ.succ = Y i j := rfl
@[simp] theorem orthogonalSumFinX2_01' : orthogonalSumFinX2 Y₂ Y 0 1 = Y₂ 0 1 := rfl
@[simp] theorem orthogonalSumFinX2_10' : orthogonalSumFinX2 Y₂ Y 1 0 = Y₂ 1 0 := rfl
@[simp] theorem orthogonalSumFinX2_11' : orthogonalSumFinX2 Y₂ Y 1 1 = Y₂ 1 1 := rfl
@[simp] theorem orthogonalSumFinX2_1s' : orthogonalSumFinX2 Y₂ Y 1 j.succ.succ = 0 := rfl
@[simp] theorem orthogonalSumFinX2_s1' : orthogonalSumFinX2 Y₂ Y i.succ.succ 1 = 0 := rfl
end orthogonalSumFinX2

theorem orthogonalSumFinX2_conj (Y₂ E₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin m) (Fin n) ℤ)
    (B₀ : Matrix (Fin m) (Fin m) ℤ) :
    (orthogonalSumFinX2 Y₂ Y)ᵀ * orthogonalSumFin2 E₀ B₀ * orthogonalSumFinX2 Y₂ Y =
        orthogonalSumFin2 (Y₂ᵀ * E₀ * Y₂) (Yᵀ * B₀ * Y) := by
  ext i j
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
    | succ j' => cases j' using Fin.cases with
      | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
      | succ j'' => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
  | succ i' => cases i' using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
      | succ j' => cases j' using Fin.cases with
        | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
        | succ j'' => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
    | succ i'' => cases j using Fin.cases with
      | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
      | succ j' => cases j' using Fin.cases with
        | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
        | succ j'' => simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]

/-- **Orthogonal sums** `E₀ ⊥ B₀` of local representations. -/
theorem orthogonal2 {p : ℕ} {E₀ E : Matrix (Fin 2) (Fin 2) ℤ} {B₀ : Matrix (Fin m) (Fin m) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} (h₁ : LocallyRepresents E₀ E p) (h₂ : LocallyRepresents B₀ B p) :
    LocallyRepresents (orthogonalSumFin2 E₀ B₀) (orthogonalSumFin2 E B) p := by
  intro k
  obtain ⟨U, hU⟩ := h₁ k
  obtain ⟨V, hV⟩ := h₂ k
  refine ⟨orthogonalSumFinX2 U V, fun i j => ?_⟩
  rw [orthogonalSumFinX2_conj]
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => simpa using hU 0 0
    | succ j' => cases j' using Fin.cases with
      | zero => simpa using hU 0 1
      | succ j'' => simp
  | succ i' => cases i' using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simpa using hU 1 0
      | succ j' => cases j' using Fin.cases with
        | zero => simpa using hU 1 1
        | succ j'' => simp
    | succ i'' => cases j using Fin.cases with
      | zero => simp
      | succ j' => cases j' using Fin.cases with
        | zero => simp
        | succ j'' => simpa using hV i'' j''

/-- `δ = T₀₀ T₁₁ - T₀₁²`, the determinant of the leading block. -/
def dlt (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) : ℤ := T 0 0 * T 1 1 - T 0 1 * T 0 1

/-- The reduced form `δ T_{i+2, j+2} - cᵢᵀ adj(E) cⱼ`, `cᵢ = (T_{0,i+2}, T_{1,i+2})`. -/
def reduced2 (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => dlt T * T i.succ.succ j.succ.succ -
    (T 1 1 * T 0 i.succ.succ * T 0 j.succ.succ - T 0 1 * T 0 i.succ.succ * T 1 j.succ.succ -
      T 0 1 * T 1 i.succ.succ * T 0 j.succ.succ + T 0 0 * T 1 i.succ.succ * T 1 j.succ.succ)

/-- The change of basis splitting off the leading block: `[[δ 1, -adj(E) C], [0, δ 1]]`. -/
def evenS (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Matrix.of fun i j => Fin.cases
    (Fin.cases (dlt T) (fun j' => Fin.cases 0
      (fun j'' => -(T 1 1 * T 0 j''.succ.succ - T 0 1 * T 1 j''.succ.succ)) j') j)
    (fun i' => Fin.cases
      (Fin.cases 0 (fun j' => Fin.cases (dlt T)
        (fun j'' => -(T 0 0 * T 1 j''.succ.succ - T 0 1 * T 0 j''.succ.succ)) j') j)
      (fun i'' => Fin.cases 0 (fun j' => Fin.cases 0
          (fun j'' => if i'' = j'' then dlt T else 0) j') j) i') i

section evenS
variable (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (i j : Fin n)
@[simp] theorem evenS_00 : evenS T 0 0 = dlt T := rfl
@[simp] theorem evenS_01 : evenS T 0 1 = 0 := rfl
@[simp] theorem evenS_10 : evenS T 1 0 = 0 := rfl
@[simp] theorem evenS_11 : evenS T 1 1 = dlt T := rfl
@[simp] theorem evenS_0s : evenS T 0 j.succ.succ =
    -(T 1 1 * T 0 j.succ.succ - T 0 1 * T 1 j.succ.succ) := rfl
@[simp] theorem evenS_1s : evenS T 1 j.succ.succ =
    -(T 0 0 * T 1 j.succ.succ - T 0 1 * T 0 j.succ.succ) := rfl
@[simp] theorem evenS_s0 : evenS T i.succ.succ 0 = 0 := rfl
@[simp] theorem evenS_s1 : evenS T i.succ.succ 1 = 0 := rfl
@[simp] theorem evenS_ss : evenS T i.succ.succ j.succ.succ = if i = j then dlt T else 0 := rfl
@[simp] theorem reduced2_apply : reduced2 T i j = dlt T * T i.succ.succ j.succ.succ -
    (T 1 1 * T 0 i.succ.succ * T 0 j.succ.succ - T 0 1 * T 0 i.succ.succ * T 1 j.succ.succ -
      T 0 1 * T 1 i.succ.succ * T 0 j.succ.succ + T 0 0 * T 1 i.succ.succ * T 1 j.succ.succ) := rfl
end evenS

theorem evenS_conj (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (hT : Tᵀ = T) :
    (evenS T)ᵀ * T * evenS T = orthogonalSumFin2 !![dlt T ^ 2 * T 0 0, dlt T ^ 2 * T 0 1;
      dlt T ^ 2 * T 0 1, dlt T ^ 2 * T 1 1]
      (Matrix.of fun i j => dlt T * reduced2 T i j) := by
  have hs (i j : Fin (n + 2)) : T j i = T i j := by simpa using congrFun (congrFun hT i) j
  have h10 := hs 0 1
  have hs0 (i : Fin n) : T i.succ.succ 0 = T 0 i.succ.succ := hs 0 i.succ.succ
  have hs1 (i : Fin n) : T i.succ.succ 1 = T 1 i.succ.succ := hs 1 i.succ.succ
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i <;>
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, ite_mul, mul_ite, h10,
      hs0, hs1, dlt,
      -mul_eq_zero, -zero_eq_mul] <;> ring

theorem evenS_det (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) : (evenS T).det = dlt T ^ (n + 2) := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Fin.prod_univ_succ, Finset.prod_const, pow_succ]; ring
  · intro i j hij
    cases i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ i' => cases i' using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => simp
        | succ j' => cases j' using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j'' => exact absurd hij (by simp [Fin.lt_def])
      | succ i'' => cases j using Fin.cases with
        | zero => simp
        | succ j' => cases j' using Fin.cases with
          | zero => simp
          | succ j'' =>
            have : i'' ≠ j'' := fun h => by subst h; exact lt_irrefl _ hij
            simp [this]

end KimKimOh.NAry
