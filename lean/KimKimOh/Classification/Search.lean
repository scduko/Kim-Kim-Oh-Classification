import KimKimOh.Classification.Reduce

/-!
# Kernel searches for representations

To show that a concrete lattice `L` does not represent a concrete lattice `T`:

* `coord_sq_le'`: if `G u = d eᵢ`, then `d vᵢ² ≤ uᵢ Q(v)` (Cauchy–Schwarz for `u`), so the vectors
  of bounded norm lie in a box (`bounds_of_certificate`);
* `searchL`: a depth-first search over the candidates for the images of the basis of `T`, on
  lists of integers; `searchL_complete` shows it succeeds whenever `L` represents `T`, so
  `searchL … = false` (checked by the kernel) proves `¬ L.Represents T`
  (`not_represents_of_searchL`).
-/

namespace KimKimOh

open Matrix GramLattice

/-! ### Coordinates of short vectors -/

/-- **Cauchy–Schwarz.** `B(u, v)² ≤ Q(u) Q(v)`. -/
theorem bilinearForm_sq_le {ι : Type*} [Fintype ι] (L : GramLattice ι) (u v : ι → ℤ) :
    L.bilinearForm u v ^ 2 ≤ L.quadraticForm u * L.quadraticForm v := by
  have h := L.quadraticForm_nonneg (L.quadraticForm u • v - L.bilinearForm u v • u)
  have e : L.quadraticForm (L.quadraticForm u • v - L.bilinearForm u v • u) =
      L.quadraticForm u * (L.quadraticForm u * L.quadraticForm v - L.bilinearForm u v ^ 2) := by
    simp only [quadraticForm, bilinearForm_sub_left, bilinearForm_sub_right, bilinearForm_smul_left,
        bilinearForm_smul_right, bilinearForm_comm L v u]
    ring
  rw [e] at h
  rcases (L.quadraticForm_nonneg u).lt_or_eq with hu | hu
  · nlinarith
  · have hu0 : u = 0 := (L.quadraticForm_eq_zero_iff).mp hu.symm
    simp [hu0, bilinearForm_zero_left, quadraticForm]

/-- **Coordinates of short vectors, with a certificate.** If `G u = d eᵢ` with `d > 0`, then
`d vᵢ² ≤ uᵢ Q(v)`. -/
theorem coord_sq_le' {n : ℕ} (L : GramLattice (Fin n)) (i : Fin n) (u : Fin n → ℤ) {d : ℤ}
    (hd : 0 < d) (hu : L.gram *ᵥ u = d • Pi.single i 1) (v : Fin n → ℤ) :
    d * v i ^ 2 ≤ u i * L.quadraticForm v := by
  have hbf : L.bilinearForm u v = d * v i := by
    rw [bilinearForm_comm]
    simp only [bilinearForm, hu]
    simp [dotProduct, Pi.single_apply, mul_comm]
  have hqu : L.quadraticForm u = d * u i := by
    simp only [quadraticForm, bilinearForm, hu]
    simp [dotProduct, Pi.single_apply, mul_comm]
  have h := bilinearForm_sq_le L u v
  rw [hbf, hqu] at h
  have : d * (d * v i ^ 2) ≤ d * (u i * L.quadraticForm v) := by nlinarith
  exact le_of_mul_le_mul_left this hd

/-- The box bound from certificates `G uᵢ = d eᵢ`: the vectors of norm at most `N` satisfy
`|vᵢ| ≤ bᵢ` when `uᵢᵢ N < d (bᵢ + 1)²`. -/
theorem bounds_of_certificate {n : ℕ} (L : GramLattice (Fin n)) {N : ℤ} (b : Fin n → ℕ)
    (U : Matrix (Fin n) (Fin n) ℤ) {d : ℤ} (hd : 0 < d)
    (hU : ∀ i, L.gram *ᵥ (fun a => U a i) = d • Pi.single i 1)
    (hb : ∀ i, U i i * N < d * ((b i : ℤ) + 1) ^ 2) {v : Fin n → ℤ}
    (hv : L.quadraticForm v ≤ N) (i : Fin n) : -(b i : ℤ) ≤ v i ∧ v i ≤ b i := by
  have h1 := coord_sq_le' L i _ hd (hU i) v
  have hUii : 0 ≤ U i i := by
    have := coord_sq_le' L i _ hd (hU i) (Pi.single i 1)
    have hq := L.quadraticForm_pos (v := Pi.single i 1) (by simp)
    simp at this
    nlinarith
  have h2 : U i i * L.quadraticForm v ≤ U i i * N := mul_le_mul_of_nonneg_left hv hUii
  have h3 : v i ^ 2 < ((b i : ℤ) + 1) ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [hb i]
  have h4 := abs_lt_of_sq_lt_sq' h3 (by positivity)
  constructor <;> linarith [h4.1, h4.2]

/-! ### Integer lists

The kernel evaluates the search on lists of integers: much faster, and with much less memory,
than on vectors `Fin n → ℤ` and matrices, whose entries and sums it would have to unfold. -/

/-- The dot product of two lists. -/
def dotL : List ℤ → List ℤ → ℤ
  | a :: u, b :: v => a * b + dotL u v
  | _, _ => 0

/-- A matrix (a list of rows) times a vector. -/
def mulVecL (G : List (List ℤ)) (v : List ℤ) : List ℤ :=
  G.map fun r => dotL r v

/-- The rows of a matrix, as lists. -/
def matrixL {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (M i)

/-- An entry of a matrix given by its rows (`0` outside the range). -/
def entryL (T : List (List ℤ)) (i j : ℕ) : ℤ :=
  (T.getD i []).getD j 0

/-- The integer lists `v` with `|vᵢ| ≤ bᵢ`. -/
def boxL : List ℕ → List (List ℤ)
  | [] => [[]]
  | b :: bs => (intRange b).flatMap fun a => (boxL bs).map (a :: ·)

theorem dotL_ofFn : ∀ {n : ℕ} (u v : Fin n → ℤ), dotL (List.ofFn u) (List.ofFn v) = u ⬝ᵥ v
  | 0, u, v => by simp [dotL, dotProduct]
  | n + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ, dotL, dotL_ofFn, dotProduct, dotProduct,
      Fin.sum_univ_succ]

theorem mulVecL_ofFn {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    mulVecL (matrixL G) (List.ofFn v) = List.ofFn (G *ᵥ v) := by
  simp only [mulVecL, matrixL, List.map_ofFn]
  congr 1
  funext i
  simp [dotL_ofFn, mulVec]

theorem dotL_mulVecL_ofFn {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    dotL (List.ofFn u) (mulVecL (matrixL G) (List.ofFn v)) = u ⬝ᵥ (G *ᵥ v) := by
  rw [mulVecL_ofFn, dotL_ofFn]

theorem entryL_matrixL {k : ℕ} (T : Matrix (Fin k) (Fin k) ℤ) {i j : ℕ} (hi : i < k) (hj : j < k) :
    entryL (matrixL T) i j = T ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [entryL, matrixL, List.getD_eq_getElem?_getD, hi, hj]

theorem mem_boxL : ∀ {n : ℕ} {b : Fin n → ℕ} {v : Fin n → ℤ},
    (∀ i, -(b i : ℤ) ≤ v i ∧ v i ≤ b i) → List.ofFn v ∈ boxL (List.ofFn b)
  | 0, b, v, _ => by simp [boxL]
  | n + 1, b, v, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [boxL, List.mem_flatMap, List.mem_map]
    exact ⟨v 0, mem_intRange.mpr (h 0), _, mem_boxL fun i => h i.succ, rfl⟩

theorem getD_matrixL {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) {i : ℕ} (hi : i < m) :
    (matrixL M).getD i [] = List.ofFn (M ⟨i, hi⟩) := by
  simp [matrixL, List.getD_eq_getElem?_getD, hi]

/-! ### The search -/

/-- The candidates for the image of the `j`-th basis vector of `T`: the vectors of the box `b`
of norm `T_jj`, each with its image under `G`. -/
def levelL (G : List (List ℤ)) (b : List ℕ) (T : List (List ℤ)) (j : ℕ) :
    List (List ℤ × List ℤ) :=
  ((boxL b).filter fun v => dotL v (mulVecL G v) == entryL T j j).map fun v => (v, mulVecL G v)

/-- Extend a partial list of images `pre` (the images of `0, …, |pre| - 1`) by `fuel` more
vectors, the image of `j` taken from `C j`, with the Gram matrix `T`. -/
def searchL (T : List (List ℤ)) (C : List (List (List ℤ × List ℤ))) :
    ℕ → List (List ℤ) → Bool :=
  Nat.rec (fun _ => true) fun _ r pre =>
    (C.getD pre.length []).any fun v =>
      ((List.range pre.length).all fun t => dotL (pre.getD t []) v.2 == entryL T t pre.length) &&
        r (pre ++ [v.1])

/-- The images of `0, …, j - 1`, padded with `[]`. -/
def imgsL {n k : ℕ} (x : Fin k → Fin n → ℤ) (t : ℕ) : List ℤ :=
  if h : t < k then List.ofFn (x ⟨t, h⟩) else []

theorem searchL_complete {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (C : List (List (List ℤ × List ℤ))) (x : Fin k → Fin n → ℤ)
    (hx : ∀ i j, x i ⬝ᵥ (G *ᵥ x j) = T i j)
    (hmem : ∀ i : Fin k, (List.ofFn (x i), mulVecL (matrixL G) (List.ofFn (x i))) ∈ C.getD i []) :
    ∀ f j, j + f = k → searchL (matrixL T) C f ((List.range j).map (imgsL x)) = true := by
  intro f
  induction f with
  | zero => intro j _; rfl
  | succ f ih =>
    intro j hj
    have hjk : j < k := by omega
    show ((C.getD _ []).any fun v => _) = true
    rw [List.any_eq_true]
    simp only [List.length_map, List.length_range]
    refine ⟨_, hmem ⟨j, hjk⟩, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range, imgsL,
        show t < k by omega, dite_true]
      rw [dotL_mulVecL_ofFn, hx, entryL_matrixL T (by omega) hjk]
    · have := ih (j + 1) (by omega)
      rw [List.range_succ, List.map_append] at this
      simp only [List.map_cons, List.map_nil, imgsL, hjk, dite_true] at this
      exact this

/-! ### Symmetries -/

/-- The signed permutation matrix with `P a (π a) = s a`. -/
def spMatrix {n : ℕ} (π : List ℕ) (s : List ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a i => if π.getD a 0 = i then s.getD a 0 else 0

/-- The columns `Pc` of a matrix `P` satisfy `Pᵀ G P = G`. -/
def isometricL (n : ℕ) (G Pc : List (List ℤ)) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    dotL (Pc.getD i []) (mulVecL G (Pc.getD j [])) == entryL G i j

theorem eq_of_isometricL {n : ℕ} (L : GramLattice (Fin n)) (P : Matrix (Fin n) (Fin n) ℤ)
    (h : isometricL n (matrixL L.gram) (matrixL Pᵀ) = true) : Pᵀ * L.gram * P = L.gram := by
  ext i j
  simp only [isometricL, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h i i.2 j j.2
  rw [getD_matrixL _ i.2, getD_matrixL _ j.2, dotL_mulVecL_ofFn, entryL_matrixL _ i.2 j.2] at this
  rw [transpose_mul_mul_apply]
  exact this

/-- `p a b` for the corresponding entries of two lists of the same length. -/
def allPairs {α β : Type*} (p : α → β → Bool) : List α → List β → Bool
  | a :: l, b :: m => p a b && allPairs p l m
  | [], [] => true
  | _, _ => false

theorem exists_of_allPairs {α β : Type*} (p : α → β → Bool) :
    ∀ {l : List α} {m : List β}, allPairs p l m = true → ∀ a ∈ l, ∃ b ∈ m, p a b = true
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [allPairs] at h
  | a' :: l, b :: m, h, a, ha => by
    simp only [allPairs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · obtain ⟨b', hb', h'⟩ := exists_of_allPairs p h.2 a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- **A failed search refutes a representation.** The hypotheses are checked by the kernel:

* the literal Gram matrices `G₀`, `T₀`, and their rows `Gr`, `Tr`;
* the certificates `G₀ uᵢ = d eᵢ` (`uᵢ` the columns of `U`), which put the vectors of norm at
  most `N` in the box `b`;
* symmetries `P` of `G₀` (`Pᵀ G₀ P = G₀`), one for each candidate `v` for the image of the first
  basis vector of `T`, with `P v` in `roots`;
* the failed searches from the vectors of `roots`. -/
theorem not_represents_of_searchL {n k : ℕ} (L : GramLattice (Fin n))
    (T : GramLattice (Fin (k + 1))) (G₀ : Matrix (Fin n) (Fin n) ℤ) (hG : L.gram = G₀)
    (T₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hT : T.gram = T₀) (N : ℤ)
    (hN : ∀ i, T₀ i i ≤ N) (b : Fin n → ℕ) (U : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : 0 < d)
    (hU : ∀ i, G₀ *ᵥ (fun a => U a i) = d • Pi.single i 1)
    (hb : ∀ i, U i i * N < d * ((b i : ℤ) + 1) ^ 2)
    (Gr Tr : List (List ℤ)) (br : List ℕ) (hGr : matrixL G₀ = Gr) (hTr : matrixL T₀ = Tr)
    (hbr : List.ofFn b = br) (syms : List (Matrix (Fin n) (Fin n) ℤ)) (roots : List (List ℤ))
    (hsym : syms.all (fun P => isometricL n Gr (matrixL Pᵀ)) = true)
    (hcov : allPairs (fun v P => roots.contains (mulVecL (matrixL P) v.1)) (levelL Gr br Tr 0)
      syms = true)
    (hs : roots.all (fun r => !searchL Tr ((List.range (k + 1)).map (levelL Gr br Tr)) k [r]) =
      true) :
    ¬ L.Represents T := by
  intro h
  rw [represents_iff_vectors] at h
  obtain ⟨x, hx⟩ := h
  subst hG hT hGr hTr hbr
  -- a symmetry `P` taking the image of the first basis vector to `roots`
  have hq : ∀ i, L.quadraticForm (x i) = T.gram i i := fun i => hx i i
  have hlev : ∀ (y : Fin n → ℤ) (j : Fin (k + 1)), L.quadraticForm y = T.gram j j →
      (List.ofFn y, mulVecL (matrixL L.gram) (List.ofFn y)) ∈ levelL (matrixL L.gram) (List.ofFn b)
        (matrixL T.gram) j := fun y j hy => by
    refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_boxL (bounds_of_certificate L b U hd hU hb
      (by rw [hy]; exact hN j)), ?_⟩, rfl⟩
    rw [dotL_mulVecL_ofFn, entryL_matrixL _ j.2 j.2, beq_iff_eq]
    exact hy
  obtain ⟨P, hP, hPr⟩ := exists_of_allPairs _ hcov _ (hlev (x 0) 0 (hq 0))
  have hPG := eq_of_isometricL L P (List.all_eq_true.mp hsym P hP)
  -- the representation `P x`
  set x' : Fin (k + 1) → Fin n → ℤ := fun i => P *ᵥ x i
  have hx' : ∀ i j, x' i ⬝ᵥ (L.gram *ᵥ x' j) = T.gram i j := fun i j => by
    have : x' i ⬝ᵥ (L.gram *ᵥ x' j) = x i ⬝ᵥ ((Pᵀ * L.gram * P) *ᵥ x j) := by
      simp only [x', ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [this, hPG]
    exact hx i j
  have hmem : ∀ i : Fin (k + 1), (List.ofFn (x' i), mulVecL (matrixL L.gram) (List.ofFn (x' i))) ∈
      ((List.range (k + 1)).map (levelL (matrixL L.gram) (List.ofFn b)
      (matrixL T.gram))).getD i [] :=
    fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
      exact hlev _ i (hx' i i)
  have := searchL_complete L.gram T.gram _ x' hx' hmem k 1 (by omega)
  simp only [List.range_one, List.map_cons, List.map_nil, imgsL, Nat.zero_lt_succ, dite_true]
    at this
  have hr : List.ofFn (x' 0) ∈ roots := by
    rw [List.contains_iff_mem] at hPr
    rw [← mulVecL_ofFn]
    exact hPr
  have := List.all_eq_true.mp hs _ hr
  simp_all

end KimKimOh
