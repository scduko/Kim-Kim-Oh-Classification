import KimKimOh.Classification.Search
import KimKimOh.UniversalityCriteria.Reduce3

/-!
# The finite representation calculation (Appendix A): checkers and their soundness

Fix a host `W` (a lattice on `Fin n`, with Gram matrix given by its rows `G`) and `t`. The family
is `W ⊥ K` with `min K ≥ t`. The kernel evaluates the following tests on lists of integers
(`dotL`, `mulVecL` of `Classification/Search.lean`), and each has a soundness theorem.

* `validTail`: a triple `x, y, z` of vectors of `W` with `Q(x) = a`, `(x, y) = u`, `(x, z) = v`
  that satisfies (7) for the pattern `(a, b, u, v, w)`. Then `Γ(a, b, c; u, v, w)` is represented
  by a member of the family for every `c ≥ 8` (`represents_of_validTail`).
* `validSmall`: a certificate for one matrix `Γ(a, b, c; u, v, w)`: a triple whose residual binary
  matrix is `m (i, j)ᵀ(i, j)` with `m ≥ t` (`SCertificate.r1`; rank 0 is `i = j = 0`), a triple
  whose residual is positive definite of minimum at least `t` (`SCertificate.r2`, tested by
  `rank2MinBox`), or an isometry with a member of the row (`SCertificate.iso`). See
  `represents_or_isometric_of_validSmall`.
* `represents_of_large_b`: the case `b ≥ 5` of A.1, by hand.
* `family_cover`: the three cases together with the reduction of `Reduce3.lean`: every ternary
  lattice is isometric to a member of the row or is represented by a member of the family, with a
  complement of rank at most 3.
* `exclusionL`: the search showing that `Γ(a, b, c; u, v, w)` with `a < t` is represented by no
  member of the family (`not_represents_of_exclusionL`): every triple of candidates in `W` leaves a
  residual binary matrix that takes a negative value or a value in `[1, t - 1]` at one of eight
  probes.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

/-- A pattern `(a, b, u, v, w)`. -/
abbrev Pattern := ℤ × ℤ × ℤ × ℤ × ℤ

/-- A Gram code `(a, b, c, u, v, w)`: diagonal `a, b, c` and upper entries `u, v, w`. -/
abbrev Code := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-! ### Integer intervals and lists -/

/-- The integers `lo, …, hi`. -/
def intIcc (lo hi : ℤ) : List ℤ := (List.range (hi + 1 - lo).toNat).map fun i : ℕ => lo + i

theorem mem_intIcc {lo hi x : ℤ} : x ∈ intIcc lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [intIcc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(x - lo).toNat, by omega, by omega⟩

/-- The pairing `xᵀ G y` of two lists. -/
def bilinearFormL (G : List (List ℤ)) (x y : List ℤ) : ℤ := dotL x (mulVecL G y)

theorem bilinearFormL_ofFn {n : ℕ} (W : GramLattice (Fin n)) (x y : Fin n → ℤ) :
    bilinearFormL (matrixL W.gram) (List.ofFn x) (List.ofFn y) = W.bilinearForm x y :=
  dotL_mulVecL_ofFn W.gram x y

theorem exists_ofFn {n : ℕ} {l : List ℤ} (h : l.length = n) :
    ∃ x : Fin n → ℤ, l = List.ofFn x := by
  subst h
  exact ⟨fun i => l.get i, (List.ofFn_get l).symm⟩

/-! ### Triples of host vectors -/

/-- `x, y, z` have length `n`, and `Q(x) = a`, `(x, y) = u`, `(x, z) = v`. -/
def tripleOK (G : List (List ℤ)) (n : ℕ) (a u v : ℤ) (x y z : List ℤ) : Bool :=
  x.length == n && y.length == n && z.length == n && bilinearFormL G x x == a &&
    bilinearFormL G x y == u &&
    bilinearFormL G x z == v

theorem tripleOK_spec {n : ℕ} (W : GramLattice (Fin n)) {a u v : ℤ} {x y z : List ℤ}
    (h : tripleOK (matrixL W.gram) n a u v x y z = true) :
    ∃ X Y Z : Fin n → ℤ, x = List.ofFn X ∧ y = List.ofFn Y ∧ z = List.ofFn Z ∧
      W.bilinearForm X X = a ∧ W.bilinearForm X Y = u ∧ W.bilinearForm X Z = v := by
  simp only [tripleOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨X, rfl⟩ := exists_ofFn hx
  obtain ⟨Y, rfl⟩ := exists_ofFn hy
  obtain ⟨Z, rfl⟩ := exists_ofFn hz
  rw [bilinearFormL_ofFn] at h1 h2 h3
  exact ⟨X, Y, Z, rfl, rfl, rfl, h1, h2, h3⟩

/-! ### The tail `c ≥ 8` -/

/-- Condition (7) for the triple `x, y, z` and the pattern `(a, b, u, v, w)`: with
`d = b - Q(y)`, `e = w - (y, z)` and `n = Q(z)`, either `d = e = 0` and `8 - n ≥ t`, or `d ≥ t`
and `d (8 - n - t) ≥ e²`. -/
def validTail (G : List (List ℤ)) (n : ℕ) (t a b u v w : ℤ) (x y z : List ℤ) : Bool :=
  tripleOK G n a u v x y z &&
    ((b - bilinearFormL G y y == 0 && w -
      bilinearFormL G y z == 0 && decide (t + bilinearFormL G z z ≤ 8)) ||
      (decide (t ≤ b - bilinearFormL G y y) &&
        decide ((w - bilinearFormL G y z) * (w - bilinearFormL G y z) ≤
        (b - bilinearFormL G y y) * (8 - bilinearFormL G z z - t))))

/-- Some certificate of the list is valid for the pattern `(a, b, u, v, w)`. -/
def tailOK (G : List (List ℤ)) (n : ℕ) (t : ℤ) (certs : List (Pattern × List ℤ × List ℤ × List ℤ))
    (a b u v w : ℤ) : Bool :=
  certs.any fun c => c.1 == (a, b, u, v, w) && validTail G n t a b u v w c.2.1 c.2.2.1 c.2.2.2

/-- **The tail** (A.2). A valid triple represents `Γ(a, b, c; u, v, w)` in a member of the family
for every `c ≥ 8`: with `K = ⟨c - n⟩` in the first case and `K = [d, e, c - n]` in the second. -/
theorem represents_of_validTail {n : ℕ} (W : GramLattice (Fin n)) {t a b c u v w : ℤ} (ht : 0 < t)
    (hc : 8 ≤ c) (T : GramLattice (Fin 3)) (hT : T.gram = !![a, u, v; u, b, w; v, w, c])
    {x y z : List ℤ} (h : validTail (matrixL W.gram) n t a b u v w x y z = true) :
    ∃ (m : ℕ) (K : GramLattice (Fin m)),
        m ≤ 3 ∧ MinimumGe t K ∧ (W.orthogonalSum K).Represents T := by
  simp only [validTail, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h3, hres⟩ := h
  obtain ⟨X, Y, Z, rfl, rfl, rfl, hXX, hXY, hXZ⟩ := tripleOK_spec W h3
  simp only [bilinearFormL_ofFn] at hres
  rcases hres with ⟨⟨hd, he⟩, hn⟩ | ⟨hd, he⟩
  · have hm : 0 < c - W.bilinearForm Z Z := by linarith
    refine ⟨1, ofGram1 _ hm, by norm_num, minimumGe_ofGram1 hm (by linarith), ?_⟩
    refine represents_of_parts W _ T hT X Y Z 0 0 (fun _ => 1) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [bilinearForm_zero_left, add_zero]
      exact hXX
    · rw [bilinearForm_zero_left]
      linarith
    · simp only [ofGram1_bilinearForm]
      ring
    · rw [bilinearForm_zero_left, add_zero]
      exact hXY
    · rw [bilinearForm_zero_left, add_zero]
      exact hXZ
    · rw [bilinearForm_zero_left]
      linarith
  · have hd0 : 0 < b - W.bilinearForm Y Y := by linarith
    have hc8 : 0 ≤ (b - W.bilinearForm Y Y) * (c - 8) := mul_nonneg hd0.le (by linarith)
    have hδ' : t * (b - W.bilinearForm Y Y) ≤
        (b - W.bilinearForm Y Y) * (c - W.bilinearForm Z Z) -
        (w - W.bilinearForm Y Z) * (w - W.bilinearForm Y Z) := by
      nlinarith
    have hδ : 0 < (b - W.bilinearForm Y Y) * (c - W.bilinearForm Z Z) -
        (w - W.bilinearForm Y Z) * (w - W.bilinearForm Y Z) := by
      nlinarith
    refine ⟨2, ofGram2 _ _ _ hd0 hδ, by norm_num,
        minimumGe_ofGram2 hd0 hδ (rank2_min_of_det ht hd hδ'), ?_⟩
    refine represents_of_parts W _ T hT X Y Z 0 ![1, 0] ![0, 1] ?_ ?_ ?_ ?_ ?_ ?_
    · rw [bilinearForm_zero_left, add_zero]
      exact hXX
    · simp [ofGram2_bilinearForm]
    · simp [ofGram2_bilinearForm]
    · rw [bilinearForm_zero_left, add_zero]
      exact hXY
    · rw [bilinearForm_zero_left, add_zero]
      exact hXZ
    · simp [ofGram2_bilinearForm]

/-! ### The matrices with `c ≤ 7` -/

/-- A certificate for one matrix `Γ(a, b, c; u, v, w)`. -/
inductive SCertificate where
  /-- A triple with residual `m (i, j)ᵀ(i, j)`. -/
  | r1 (x y z : List ℤ) (m i j : ℤ)
  /-- A triple with a positive-definite residual of minimum at least `t`. -/
  | r2 (x y z : List ℤ)
  /-- An isometry (columns `X`, rows `Y` of the inverse) with the `k`-th member of the row. -/
  | iso (k : ℕ) (X Y : List (List ℤ))

/-- The form `[d, e, f]` is positive definite with minimum at least `t`: its values at the nonzero
points of the box `|s|, |h| ≤ 6` are at least `t`, and `t d, t f ≤ 49 (d f - e²)`. -/
def rank2MinBox (t d e f : ℤ) : Bool :=
  decide (0 < d) && decide (0 < d * f - e * e) && decide (t * d ≤ (d * f - e * e) * 49) &&
    decide (t * f ≤ (d * f - e * e) * 49) &&
    (intRange 6).all fun s => (intRange 6).all fun h =>
      (s == 0 && h == 0) || decide (t ≤ d * s ^ 2 + 2 * e * s * h + f * h ^ 2)

theorem rank2MinBox_spec {t d e f : ℤ} (h : rank2MinBox t d e f = true) :
    ∃ (hd : 0 < d) (hδ : 0 < d * f - e * e), MinimumGe t (ofGram2 d e f hd hδ) := by
  simp only [rank2MinBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd, hδ⟩, h1⟩, h2⟩, hbox⟩ := h
  have e49 : (((6 : ℕ) : ℤ) + 1) ^ 2 = 49 := by norm_num
  refine ⟨hd, hδ, minimumGe_ofGram2 hd hδ (rank2_min_of_box 6 hd hδ (by rw [e49]; exact h1)
    (by rw [e49]; exact h2) ?_)⟩
  intro s hs r hr hsr
  rcases hbox s hs r hr with ⟨rfl, rfl⟩ | h'
  · simp at hsr
  · exact h'

/-- The columns `Xc` and the rows `Yr` give matrices `X`, `Y` with `Xᵀ T X = D` and `Y X = 1`. -/
def isotropicOK (T D Xc Yr : List (List ℤ)) : Bool :=
  (List.range 3).all fun i =>
    (Xc.getD i []).length == 3 && (Yr.getD i []).length == 3 &&
      (List.range 3).all fun j =>
        bilinearFormL T (Xc.getD i []) (Xc.getD j []) == entryL D i j &&
          dotL (Yr.getD i []) (Xc.getD j []) == (if i = j then 1 else 0)

theorem isometric_of_isotropicOK (T M : GramLattice (Fin 3)) {Xc Yr : List (List ℤ)}
    (h : isotropicOK (matrixL T.gram) (matrixL M.gram) Xc Yr = true) : T.Isometric M := by
  simp only [isotropicOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  have hx : ∀ i : Fin 3, ∃ x : Fin 3 → ℤ, Xc.getD i [] = List.ofFn x := fun i =>
    exists_ofFn (h i i.2).1.1
  have hy : ∀ i : Fin 3, ∃ y : Fin 3 → ℤ, Yr.getD i [] = List.ofFn y := fun i =>
    exists_ofFn (h i i.2).1.2
  choose x hx using hx
  choose y hy using hy
  refine ⟨Matrix.of fun p i => x i p, ?_, Matrix.of fun i p => y i p, ?_⟩
  · ext i j
    rw [transpose_mul_mul_apply]
    have := ((h i i.2).2 j j.2).1
    rw [hx i, hx j, bilinearFormL_ofFn, entryL_matrixL _ i.2 j.2] at this
    exact this
  · rw [mul_eq_one_comm]
    ext i j
    have := ((h i i.2).2 j j.2).2
    rw [hy i, hx j, dotL_ofFn] at this
    have hij : ((i : ℕ) = j) ↔ i = j := Fin.ext_iff.symm
    simp only [hij] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact this

/-- The certificate `s` is valid for `Γ(a, b, c; u, v, w)`; `Ds` holds the Gram matrices of the
row. -/
def validSmall (G : List (List ℤ)) (n : ℕ) (Ds : List (List (List ℤ))) (t a b c u v w : ℤ) :
    SCertificate → Bool
  | .r1 x y z m i j =>
    tripleOK G n a u v x y z && decide (t ≤ m) && b - bilinearFormL G y y == m * i * i &&
      w - bilinearFormL G y z == m * i * j && c - bilinearFormL G z z == m * j * j
  | .r2 x y z =>
    tripleOK G n a u v x y z && rank2MinBox t (b - bilinearFormL G y y) (w - bilinearFormL G y z)
        (c - bilinearFormL G z z)
  | .iso k X Y =>
    decide (k < Ds.length) && isotropicOK [[a, u, v], [u, b, w], [v, w, c]] (Ds.getD k []) X Y

/-- Some certificate of the list is valid for `Γ(a, b, c; u, v, w)`. -/
def smallOK (G : List (List ℤ)) (n : ℕ) (Ds : List (List (List ℤ))) (t : ℤ)
    (certs : List (Code × SCertificate)) (a b c u v w : ℤ) : Bool :=
  certs.any fun s => s.1 == (a, b, c, u, v, w) && validSmall G n Ds t a b c u v w s.2

theorem matrixL_rank3 (a b c u v w : ℤ) :
    matrixL (!![a, u, v; u, b, w; v, w, c] : Matrix (Fin 3) (Fin 3) ℤ) =
      [[a, u, v], [u, b, w], [v, w, c]] := by
  simp [matrixL, List.ofFn_succ]

/-- **The remaining Gram matrices** (A.3). A valid certificate gives an isometry with a member of
the row, or a representation by a member of the family. -/
theorem represents_or_isometric_of_validSmall {n : ℕ} (W : GramLattice (Fin n))
    (D : List (GramLattice (Fin 3))) {t a b c u v w : ℤ} (ht : 0 < t) (T : GramLattice (Fin 3))
    (hT : T.gram = !![a, u, v; u, b, w; v, w, c]) {s : SCertificate}
    (h : validSmall (matrixL W.gram) n (D.map fun M => matrixL M.gram) t a b c u v w s = true) :
    (∃ M ∈ D, T.Isometric M) ∨
      ∃ (m : ℕ) (K : GramLattice (Fin m)),
      m ≤ 3 ∧ MinimumGe t K ∧ (W.orthogonalSum K).Represents T := by
  cases s with
  | r1 x y z m i j =>
    right
    simp only [validSmall, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h3, hm⟩, hd⟩, he⟩, hf⟩ := h
    obtain ⟨X, Y, Z, rfl, rfl, rfl, hXX, hXY, hXZ⟩ := tripleOK_spec W h3
    simp only [bilinearFormL_ofFn] at hd he hf
    have hm0 : 0 < m := by linarith
    refine ⟨1, ofGram1 m hm0, by norm_num, minimumGe_ofGram1 hm0 hm, ?_⟩
    refine represents_of_parts W _ T hT X Y Z 0 (fun _ => i) (fun _ => j) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [bilinearForm_zero_left, add_zero]
      exact hXX
    · simp only [ofGram1_bilinearForm]
      linarith
    · simp only [ofGram1_bilinearForm]
      linarith
    · rw [bilinearForm_zero_left, add_zero]
      exact hXY
    · rw [bilinearForm_zero_left, add_zero]
      exact hXZ
    · simp only [ofGram1_bilinearForm]
      linarith
  | r2 x y z =>
    right
    simp only [validSmall, Bool.and_eq_true] at h
    obtain ⟨h3, hbox⟩ := h
    obtain ⟨X, Y, Z, rfl, rfl, rfl, hXX, hXY, hXZ⟩ := tripleOK_spec W h3
    simp only [bilinearFormL_ofFn] at hbox
    obtain ⟨hd, hδ, hK⟩ := rank2MinBox_spec hbox
    refine ⟨2, _, by norm_num, hK, ?_⟩
    refine represents_of_parts W _ T hT X Y Z 0 ![1, 0] ![0, 1] ?_ ?_ ?_ ?_ ?_ ?_
    · rw [bilinearForm_zero_left, add_zero]
      exact hXX
    · simp [ofGram2_bilinearForm]
    · simp [ofGram2_bilinearForm]
    · rw [bilinearForm_zero_left, add_zero]
      exact hXY
    · rw [bilinearForm_zero_left, add_zero]
      exact hXZ
    · simp [ofGram2_bilinearForm]
  | iso k Xc Yr =>
    left
    simp only [validSmall, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at h
    obtain ⟨hk, hiso⟩ := h
    refine ⟨D[k], List.getElem_mem hk, isometric_of_isotropicOK T _ (Xc := Xc) (Yr := Yr) ?_⟩
    have e2 : (D.map fun M => matrixL M.gram).getD k [] = matrixL (D[k]).gram := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hT, matrixL_rank3, ← e2]
    exact hiso

/-! ### The case `b ≥ 5` -/

/-- **The case `b ≥ 5`** (A.1). Let `ε₀, ε₁, ε₂` be orthonormal in `W` and `a ≤ 3`. Take
`x = ε₀ + … + ε_{a-1}`, `y = u ε₀`, `z = v ε₁`; the residual `[b - u², w, c - v²]` has minimum at
least 4. -/
theorem represents_of_large_b {ι : Type*} [Fintype ι] (W : GramLattice ι) (ε : Fin 3 → ι → ℤ)
    (hε : ∀ i j, W.bilinearForm (ε i) (ε j) = if i = j then 1 else 0) {a b c u v w : ℤ} (ha : 0 < a)
    (ha3 : a ≤ 3) (hb : 5 ≤ b) (hbc : b ≤ c) (hu : 0 ≤ u) (hu' : 2 * u ≤ a) (hv : 0 ≤ v)
    (hv' : 2 * v ≤ a) (hw : -b ≤ 2 * w) (hw' : 2 * w ≤ b) (T : GramLattice (Fin 3))
    (hT : T.gram = !![a, u, v; u, b, w; v, w, c]) :
    ∃ (m : ℕ) (K : GramLattice (Fin m)),
        m ≤ 3 ∧ MinimumGe 4 K ∧ (W.orthogonalSum K).Represents T := by
  have h00 : W.bilinearForm (ε 0) (ε 0) = 1 := by rw [hε]; simp
  have h11 : W.bilinearForm (ε 1) (ε 1) = 1 := by rw [hε]; simp
  have h22 : W.bilinearForm (ε 2) (ε 2) = 1 := by rw [hε]; simp
  have h01 : W.bilinearForm (ε 0) (ε 1) = 0 := by rw [hε]; simp
  have h02 : W.bilinearForm (ε 0) (ε 2) = 0 := by rw [hε]; simp
  have h12 : W.bilinearForm (ε 1) (ε 2) = 0 := by rw [hε]; simp
  have h10 : W.bilinearForm (ε 1) (ε 0) = 0 := by rw [W.bilinearForm_comm]; exact h01
  have h20 : W.bilinearForm (ε 2) (ε 0) = 0 := by rw [W.bilinearForm_comm]; exact h02
  have h21 : W.bilinearForm (ε 2) (ε 1) = 0 := by rw [W.bilinearForm_comm]; exact h12
  -- the first image
  obtain ⟨X, hXX, hX0, hX1⟩ : ∃ X : ι → ℤ, W.bilinearForm X X = a ∧ W.bilinearForm X (ε 0) = 1 ∧
      (2 ≤ a → W.bilinearForm X (ε 1) = 1) := by
    have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha' with rfl | rfl | rfl
    · exact ⟨ε 0, h00, h00, fun h => absurd h (by norm_num)⟩
    · refine ⟨ε 0 + ε 1, ?_, ?_, fun _ => ?_⟩
      · simp only [bilinearForm_add_left, bilinearForm_add_right, h00, h01, h10, h11]
        norm_num
      · simp only [bilinearForm_add_left, h00, h10]
        norm_num
      · simp only [bilinearForm_add_left, h01, h11]
        norm_num
    · refine ⟨ε 0 + ε 1 + ε 2, ?_, ?_, fun _ => ?_⟩
      · simp only [bilinearForm_add_left, bilinearForm_add_right, h00, h01, h02, h10, h11, h12,
          h20, h21, h22]
        norm_num
      · simp only [bilinearForm_add_left, h00, h10, h20]
        norm_num
      · simp only [bilinearForm_add_left, h01, h11, h21]
        norm_num
  have hu1 : u = 0 ∨ u = 1 := by omega
  have hv1 : v = 0 ∨ v = 1 := by omega
  have hu2 : u * u = u := by rcases hu1 with rfl | rfl <;> norm_num
  have hv2 : v * v = v := by rcases hv1 with rfl | rfl <;> norm_num
  have hd0 : 0 < b - u * u := by rw [hu2]; omega
  have hmd : b - 1 ≤ b - u * u := by rw [hu2]; omega
  have hmf : b - 1 ≤ c - v * v := by rw [hv2]; omega
  have hδ : 0 < (b - u * u) * (c - v * v) - w * w := by
    have h1 : (b - 1) * (b - 1) ≤ (b - u * u) * (c - v * v) :=
      mul_le_mul hmd hmf (by omega) (by omega)
    have h2 : 0 ≤ (b - 2 * w) * (b + 2 * w) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨2, ofGram2 _ _ _ hd0 hδ, by norm_num, minimumGe_ofGram2 hd0 hδ
    (rank2_min_of_dominant (m := b - 1) (by norm_num) (by omega) hmd hmf (by omega) (by omega)), ?_⟩
  refine represents_of_parts W _ T hT X (u • ε 0) (v • ε 1) 0 ![1, 0] ![0, 1] ?_ ?_ ?_ ?_ ?_ ?_
  · rw [bilinearForm_zero_left, add_zero]
    exact hXX
  · simp only [bilinearForm_smul_left, bilinearForm_smul_right, h00, ofGram2_bilinearForm]
    simp
  · simp only [bilinearForm_smul_left, bilinearForm_smul_right, h11, ofGram2_bilinearForm]
    simp
  · rw [bilinearForm_zero_left, add_zero, bilinearForm_smul_right, hX0, mul_one]
  · rw [bilinearForm_zero_left, add_zero, bilinearForm_smul_right]
    by_cases h2 : 2 ≤ a
    · rw [hX1 h2, mul_one]
    · have : v = 0 := by omega
      rw [this, zero_mul]
  · simp only [bilinearForm_smul_left, bilinearForm_smul_right, h01, ofGram2_bilinearForm]
    simp

/-! ### The cover of a family -/

/-- **Every ternary lattice is isometric to a member of the row or is represented by a member of
the family** (Lemma 3.2, one half). The hypotheses `htail` and `hsmall` are checked by the kernel
on the certificates of `UniversalityCriteria/Data.lean`. -/
theorem family_cover {n : ℕ} (W : GramLattice (Fin n)) (t : ℤ) (ht3 : 3 ≤ t) (ht4 : t ≤ 4)
    (D : List (GramLattice (Fin 3))) (ε : Fin 3 → Fin n → ℤ)
    (hε : ∀ i j, W.bilinearForm (ε i) (ε j) = if i = j then 1 else 0)
    (Gr : List (List ℤ)) (hGr : matrixL W.gram = Gr) (Ds : List (List (List ℤ)))
    (hDs : (D.map fun M => matrixL M.gram) = Ds)
    (tail : List (Pattern × List ℤ × List ℤ × List ℤ)) (small : List (Code × SCertificate))
    (htail : ∀ a ∈ intIcc 1 (t - 1), ∀ b ∈ intIcc a 4, ∀ u ∈ intIcc 0 (a / 2),
      ∀ v ∈ intIcc 0 (a / 2), ∀ w ∈ intIcc (-(b / 2)) (b / 2), (u = 0 ∨ v = 0 → 0 ≤ w) →
      tailOK Gr n t tail a b u v w = true)
    (hsmall : ∀ a ∈ intIcc 1 (t - 1), ∀ b ∈ intIcc a 4, ∀ c ∈ intIcc b 7,
      ∀ u ∈ intIcc 0 (a / 2), ∀ v ∈ intIcc 0 (a / 2), ∀ w ∈ intIcc (-(b / 2)) (b / 2),
      (u = 0 ∨ v = 0 → 0 ≤ w) →
      0 < a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u →
      smallOK Gr n Ds t small a b c u v w = true)
    (T : GramLattice (Fin 3)) :
    (∃ M ∈ D, T.Isometric M) ∨
      ∃ (m : ℕ) (K : GramLattice (Fin m)),
      m ≤ 3 ∧ MinimumGe t K ∧ (W.orthogonalSum K).Represents T := by
  obtain ⟨a, b, c, u, v, w, T', hiso, hT', hmin, ha, hab, hbc, hu, hu', hv, hv', hw, hw', hsgn⟩ :=
    exists_reduced3 T
  have back : ((∃ M ∈ D, T'.Isometric M) ∨
      ∃ (m : ℕ) (K : GramLattice (Fin m)),
      m ≤ 3 ∧ MinimumGe t K ∧ (W.orthogonalSum K).Represents T') →
      (∃ M ∈ D, T.Isometric M) ∨
        ∃ (m : ℕ) (K : GramLattice (Fin m)),
        m ≤ 3 ∧ MinimumGe t K ∧ (W.orthogonalSum K).Represents T := by
    rintro (⟨M, hM, h⟩ | ⟨m, K, hm, hK, h⟩)
    · exact Or.inl ⟨M, hM, hiso.trans h⟩
    · exact Or.inr ⟨m, K, hm, hK, h.trans hiso.symm.represents⟩
  apply back
  by_cases hat : t ≤ a
  · exact Or.inr ⟨3, T', le_rfl, hmin.mono hat, represents_orthogonalSum_right W T'⟩
  push Not at hat
  by_cases hb5 : 5 ≤ b
  · obtain ⟨m, K, hm, hK, h⟩ :=
      represents_of_large_b W ε hε ha (by omega) hb5 hbc hu hu' hv hv' hw hw' T' hT'
    exact Or.inr ⟨m, K, hm, hK.mono ht4, h⟩
  push Not at hb5
  have h_a : a ∈ intIcc 1 (t - 1) := mem_intIcc.mpr ⟨by omega, by omega⟩
  have h_b : b ∈ intIcc a 4 := mem_intIcc.mpr ⟨hab, by omega⟩
  have h_u : u ∈ intIcc 0 (a / 2) := mem_intIcc.mpr ⟨hu, by omega⟩
  have h_v : v ∈ intIcc 0 (a / 2) := mem_intIcc.mpr ⟨hv, by omega⟩
  have h_w : w ∈ intIcc (-(b / 2)) (b / 2) := mem_intIcc.mpr ⟨by omega, by omega⟩
  subst hGr hDs
  by_cases hc8 : 8 ≤ c
  · have h := htail a h_a b h_b u h_u v h_v w h_w hsgn
    simp only [tailOK, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨cert, -, -, hval⟩ := h
    exact Or.inr (represents_of_validTail W (by omega) hc8 T' hT' hval)
  · push Not at hc8
    have h_c : c ∈ intIcc b 7 := mem_intIcc.mpr ⟨hbc, by omega⟩
    have hdet : 0 < a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u := by
      have := T'.gram_det_pos
      rw [hT', det_rank3] at this
      exact this
    have h := hsmall a h_a b h_b c h_c u h_u v h_v w h_w hsgn hdet
    simp only [smallOK, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨cert, -, -, hval⟩ := h
    exact represents_or_isometric_of_validSmall W D (by omega) T' hT' hval

/-! ### The exclusion search -/

/-- The probes `(s, h)` at which a residual binary matrix is evaluated. -/
def probes : List (ℤ × ℤ) :=
  [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (1, -2), (2, 1), (2, -1)]

/-- The form `[d, e, f]` takes a negative value or a value in `[1, t - 1]` at a probe, so it is
not the Gram matrix of two vectors of a lattice of minimum at least `t`. -/
def badRes (t d e f : ℤ) : Bool :=
  probes.any fun p =>
    decide (d * p.1 * p.1 + 2 * e * p.1 * p.2 + f * p.2 * p.2 < 0) ||
      (decide (0 < d * p.1 * p.1 + 2 * e * p.1 * p.2 + f * p.2 * p.2) &&
        decide (d * p.1 * p.1 + 2 * e * p.1 * p.2 + f * p.2 * p.2 < t))

/-- The vectors `x` of the box `bx` of norm at most `N`, as triples `(x, G x, Q(x))`. -/
def shortL (G : List (List ℤ)) (bx : List ℕ) (N : ℤ) : List (List ℤ × List ℤ × ℤ) :=
  ((boxL bx).map fun x => (x, mulVecL G x, dotL x (mulVecL G x))).filter fun p =>
    decide (p.2.2 ≤ N)

/-- Every triple `x, y, z` of short vectors with `Q(x) = a`, `(x, y) = u`, `(x, z) = v`,
`Q(y) ≤ b`, `Q(z) ≤ c` leaves a bad residual `[b - Q(y), w - (y, z), c - Q(z)]`. -/
def exclusionL (G : List (List ℤ)) (bx : List ℕ) (N t a b c u v w : ℤ) : Bool :=
  ((shortL G bx N).filter fun p => p.2.2 == a).all fun p1 =>
    ((shortL G bx N).filter fun p => decide (p.2.2 ≤ b) && dotL p.1 p1.2.1 == u).all fun p2 =>
      ((shortL G bx N).filter fun p => decide (p.2.2 ≤ c) && dotL p.1 p1.2.1 == v).all fun p3 =>
        badRes t (b - p2.2.2) (w - dotL p3.1 p2.2.1) (c - p3.2.2)

theorem mem_shortL {G : List (List ℤ)} {bx : List ℕ} {N : ℤ} {x : List ℤ} (hx : x ∈ boxL bx)
    (hN : bilinearFormL G x x ≤ N) : (x, mulVecL G x, bilinearFormL G x x) ∈ shortL G bx N :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, decide_eq_true hN⟩

theorem exclusionL_spec {G : List (List ℤ)} {bx : List ℕ} {N t a b c u v w : ℤ}
    (h : exclusionL G bx N t a b c u v w = true) {x y z : List ℤ} (hx : x ∈ boxL bx)
    (hy : y ∈ boxL bx) (hz : z ∈ boxL bx) (hxN : bilinearFormL G x x ≤ N)
        (hyN : bilinearFormL G y y ≤ N)
    (hzN : bilinearFormL G z z ≤ N) (hxx : bilinearFormL G x x = a) (hyy : bilinearFormL G y y ≤ b)
        (hzz : bilinearFormL G z z ≤ c)
    (hyx : bilinearFormL G y x = u) (hzx : bilinearFormL G z x = v) :
    badRes t (b - bilinearFormL G y y) (w - bilinearFormL G z y)
        (c - bilinearFormL G z z) = true := by
  have h1 := List.all_eq_true.mp h (x, mulVecL G x, bilinearFormL G x x)
    (List.mem_filter.mpr ⟨mem_shortL hx hxN, by
    simp only [beq_iff_eq]
    exact hxx⟩)
  have h2 := List.all_eq_true.mp h1 (y, mulVecL G y, bilinearFormL G y y)
    (List.mem_filter.mpr ⟨mem_shortL hy hyN, by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hyy, hyx⟩⟩)
  exact List.all_eq_true.mp h2 (z, mulVecL G z, bilinearFormL G z z)
    (List.mem_filter.mpr ⟨mem_shortL hz hzN, by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hzz, hzx⟩⟩)

/-- **A failed search excludes a ternary lattice from a family.** If `a < t` and `exclusionL` holds
(checked by the kernel), no `W ⊥ K` with `min K ≥ t` represents `Γ(a, b, c; u, v, w)`. The
certificates `G uᵢ = d eᵢ` put the vectors of norm at most `N` in the box `bx`, as in
`not_represents_of_searchL`. -/
theorem not_represents_of_exclusionL {n : ℕ} (W : GramLattice (Fin n)) {t a b c u v w : ℤ}
    (hat : a < t) (T : GramLattice (Fin 3)) (hT : T.gram = !![a, u, v; u, b, w; v, w, c]) (N : ℤ)
    (haN : a ≤ N) (hbN : b ≤ N) (hcN : c ≤ N) (bx : Fin n → ℕ) (U : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (hd : 0 < d) (hU : ∀ i, W.gram *ᵥ (fun k => U k i) = d • Pi.single i 1)
    (hb : ∀ i, U i i * N < d * ((bx i : ℤ) + 1) ^ 2) (Gr : List (List ℤ))
    (hGr : matrixL W.gram = Gr) (br : List ℕ) (hbr : List.ofFn bx = br)
    (h : exclusionL Gr br N t a b c u v w = true) {m : ℕ} (K : GramLattice (Fin m))
    (hK : MinimumGe t K) : ¬ (W.orthogonalSum K).Represents T := by
  intro hrep
  obtain ⟨X, Y, Z, k₁, k₂, k₃, h11, h22, h33, h12, h13, h23⟩ := parts_of_represents hT hrep
  subst hGr hbr
  have hX0 : 0 ≤ W.bilinearForm X X := W.quadraticForm_nonneg X
  have hY0 : 0 ≤ W.bilinearForm Y Y := W.quadraticForm_nonneg Y
  have hZ0 : 0 ≤ W.bilinearForm Z Z := W.quadraticForm_nonneg Z
  have hk20 : 0 ≤ K.bilinearForm k₂ k₂ := K.quadraticForm_nonneg k₂
  have hk30 : 0 ≤ K.bilinearForm k₃ k₃ := K.quadraticForm_nonneg k₃
  -- the first image lies in `W`
  have hk1 : k₁ = 0 := hK.eq_zero (show K.bilinearForm k₁ k₁ < t by linarith)
  subst hk1
  rw [bilinearForm_zero_left, add_zero] at h11 h12 h13
  have hbox : ∀ V : Fin n → ℤ, W.bilinearForm V V ≤ N → List.ofFn V ∈
      boxL (List.ofFn bx) := fun V hV =>
    mem_boxL (bounds_of_certificate W bx U hd hU hb hV)
  have hbad :=
    exclusionL_spec h (hbox X (by linarith)) (hbox Y (by linarith)) (hbox Z (by linarith))
    (by rw [bilinearFormL_ofFn]; linarith) (by rw [bilinearFormL_ofFn]; linarith)
    (by rw [bilinearFormL_ofFn]; linarith)
    (by rw [bilinearFormL_ofFn]; exact h11) (by rw [bilinearFormL_ofFn]; linarith)
        (by rw [bilinearFormL_ofFn]; linarith)
    (by rw [bilinearFormL_ofFn, W.bilinearForm_comm]; exact h12)
        (by rw [bilinearFormL_ofFn, W.bilinearForm_comm]; exact h13)
  simp only [bilinearFormL_ofFn] at hbad
  simp only [badRes, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    at hbad
  obtain ⟨⟨s, r⟩, -, hq⟩ := hbad
  have e22 : b - W.bilinearForm Y Y = K.bilinearForm k₂ k₂ := by linarith
  have e23 : w - W.bilinearForm Z Y = K.bilinearForm k₂ k₃ := by
    rw [W.bilinearForm_comm Z Y]; linarith
  have e33 : c - W.bilinearForm Z Z = K.bilinearForm k₃ k₃ := by linarith
  have hval : K.quadraticForm (s • k₂ + r • k₃) =
      (b - W.bilinearForm Y Y) * s * s + 2 * (w - W.bilinearForm Z Y) * s * r +
      (c - W.bilinearForm Z Z) * r * r := by
    rw [e22, e23, e33]
    simp only [quadraticForm, bilinearForm_add_left, bilinearForm_add_right, bilinearForm_smul_left,
        bilinearForm_smul_right, K.bilinearForm_comm k₃ k₂]
    ring
  simp only at hq
  rw [← hval] at hq
  rcases hq with hneg | ⟨hpos, hlt⟩
  · exact absurd (K.quadraticForm_nonneg _) (not_le.mpr hneg)
  · have h0 : s • k₂ + r • k₃ = 0 := hK.eq_zero hlt
    rw [h0, quadraticForm_zero] at hpos
    exact lt_irrefl _ hpos

end UniversalityCriteria

end KimKimOh
