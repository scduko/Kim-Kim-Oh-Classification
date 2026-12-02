import KimKimOh.Classification.Statement
import KimKimOh.Classification.Search

/-!
# The entries of each list are distinct classes

`list2_pairwise`, …, `list5_pairwise`: no two entries of `list2`, …, `list5` are isometric. With
the classification, `ncard_universalClasses` counts the isometry classes of `n`-universal lattices
of rank `u_ℤ(n)` (`classification_count`, `Classification/Main.lean`, with the lists for
`6 ≤ n ≤ 8`).

* The determinants of the entries of `list2` are `1, 2, 3, 4, 6, 3, 5, 6, 9, 4, 7`, those of
  `list4` are `1, 2, 3` and those of `list5` are `1, 2` (`Isometric.det_eq`).
* In each of the three pairs of equal determinant, one lattice has more orthogonal unit vectors:
  `⟨1,1,1,1,3⟩ ⊇ I₄` but `I₃ ⊥ A₂ ⊉ I₄`, `⟨1,1,1,2,2⟩ ⊇ I₃` but `I₂ ⊥ [2,1,2,1,2] ⊉ I₃`, and
  `⟨1,1,1,2,3⟩ ⊇ I₃` but `⟨1,1,2⟩ ⊥ A₂ ≅ I₂ ⊥ ⟨2⟩ ⊥ A₂ ⊉ I₃` (`not_isometric_of_units`, by
  `represents_complement`, since `A₂`, `[2,1,2,1,2]` and `⟨2⟩ ⊥ A₂` have no vector of norm 1).
* `list3` is `⟨1⟩ ⊥ list2`, and a unit cancels (`isometric_of_lift`).

The facts about lattices (`qf_ne_one_*`, `not_isometric_of_det`, `not_isometric_of_units`,
`pairwise_of_dets`) and the setoid `isometrySetoid` are general; the statements about the lists and
the classes are in `KimKimOh.Classification`.
-/

namespace KimKimOh

open Matrix GramLattice

/-! ### Lattices without a vector of norm 1 -/

/-- A lattice has no vector of norm 1 if none lies in the box `|yᵢ| ≤ 1`, which contains them by
`bounds_of_certificate` (certificate `G U = d`). -/
theorem quadraticForm_ne_one_of_check {n : ℕ} (T : GramLattice (Fin n))
    (U : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (hd : 0 < d) (hU : ∀ i, T.gram *ᵥ (fun k => U k i) = d • Pi.single i 1)
    (hb : ∀ i, U i i * 1 < d * (((fun _ => 1 : Fin n → ℕ) i : ℤ) + 1) ^ 2)
    (Gr : List (List ℤ)) (hG : matrixL T.gram = Gr)
    (hcheck : ∀ u ∈ boxL (List.replicate n 1), dotL u (mulVecL Gr u) ≠ 1) :
    ∀ y, T.quadraticForm y ≠ 1 := by
  intro y hy
  have hbox := mem_boxL (bounds_of_certificate T (fun _ => 1) U hd hU hb hy.le)
  rw [List.ofFn_const] at hbox
  refine hcheck _ hbox ?_
  rw [← hG, dotL_mulVecL_ofFn]
  exact hy

theorem quadraticForm_ne_one_rootA2 : ∀ y, rootA2.quadraticForm y ≠ 1 :=
  quadraticForm_ne_one_of_check _ !![2, 1; 1, 2] 3 (by norm_num) (by decide +kernel)
    (by decide +kernel)
    [[2, -1], [-1, 2]] (by decide +kernel) (by decide +kernel)

theorem quadraticForm_ne_one_bracket21212 : ∀ y, bracket21212.quadraticForm y ≠ 1 :=
  quadraticForm_ne_one_of_check _ !![3, -2, 1; -2, 4, -2; 1, -2, 3] 4 (by norm_num)
    (by decide +kernel)
    (by decide +kernel) [[2, 1, 0], [1, 2, 1], [0, 1, 2]] (by decide +kernel) (by decide +kernel)

theorem quadraticForm_ne_one_2A2 : ∀ y, (orthogonalSumFin (diagonalLatticeFin ![2])
    rootA2).quadraticForm y ≠ 1 :=
  quadraticForm_ne_one_of_check _ !![3, 0, 0; 0, 4, 2; 0, 2, 4] 6 (by norm_num) (by decide +kernel)
    (by decide +kernel) [[2, 0, 0], [0, 2, -1], [0, -1, 2]] (by decide +kernel)
    (by decide +kernel)

/-! ### Two invariants -/

theorem not_isometric_of_det {n : ℕ} {A B : GramLattice (Fin n)}
    (h : A.gram.det ≠ B.gram.det) : ¬ A.Isometric B :=
  fun hi => h hi.det_eq.symm

/-- If `A ≅ I_j ⊥ S` and `B ≅ I_k ⊥ L'` with no norm 1 in `L'` and `k < j`, then `A ≇ B`: an
isometry would make `I_k ⊥ L'` represent `I_j ⊥ S` (`represents_complement`). -/
theorem not_isometric_of_units {n j k m m' : ℕ} {L' : GramLattice (Fin m)}
    (hL' : ∀ y, L'.quadraticForm y ≠ 1) (S : GramLattice (Fin m')) {A B : GramLattice (Fin n)}
    (hA : A.Isometric (orthogonalSumFin (standardLattice j) S))
        (hB : B.Isometric (orthogonalSumFin (standardLattice k) L'))
    (hkj : k < j) : ¬ A.Isometric B := by
  intro h
  have hr : ((standardLattice k).orthogonalSum L').Represents
      ((standardLattice j).orthogonalSum S) :=
    ((isometric_orthogonalSumFin _ _).trans (hB.symm.trans (h.symm.trans
      (hA.trans (isometric_orthogonalSumFin _ _).symm)))).represents
  exact absurd (represents_complement j L' hL' S hr).1 (by omega)

/-- Entries that differ in determinant, or are otherwise known not to be isometric, are not
isometric. -/
theorem pairwise_of_dets {u : ℕ} {l : List (GramLattice (Fin u))}
    (h : l.Pairwise fun L M => L.gram.det ≠ M.gram.det ∨ ¬ L.Isometric M) :
    l.Pairwise fun L M => ¬ L.Isometric M :=
  h.imp fun hLM => hLM.elim not_isometric_of_det id

namespace Classification

/-! ### The lists -/

/-- The determinants of the entries of `list2`, at the type of the list. -/
theorem dets_list2 : list2.map (fun L => L.gram.det) = [1, 2, 3, 4, 6, 3, 5, 6, 9, 4, 7] := by
  simp only [list2, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨det_standardLattice 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (det_diagonalLatticeFin _ _).trans (by simp [Fin.prod_univ_succ])
  · exact (det_diagonalLatticeFin _ _).trans (by simp [Fin.prod_univ_succ])
  · exact (det_diagonalLatticeFin _ _).trans (by simp [Fin.prod_univ_succ])
  · exact (det_diagonalLatticeFin _ _).trans (by simp [Fin.prod_univ_succ])
  · exact (det_orthogonalSumFin (standardLattice 3) rootA2).trans
      (by rw [det_standardLattice, det_rootA2]; rfl)
  · exact (det_orthogonalSumFin (standardLattice 3) bracket213).trans
      (by rw [det_standardLattice, det_bracket213]; rfl)
  · exact (det_orthogonalSumFin (diagonalLatticeFin ![1, 1, 2]) rootA2).trans
      (by rw [det_diagonalLatticeFin, det_rootA2]; simp [Fin.prod_univ_succ])
  · exact (det_orthogonalSumFin (diagonalLatticeFin ![1, 1, 3]) rootA2).trans
      (by rw [det_diagonalLatticeFin, det_rootA2]; simp [Fin.prod_univ_succ])
  · exact (det_orthogonalSumFin (standardLattice 2) bracket21212).trans
      (by rw [det_standardLattice, det_bracket21212]; rfl)
  · exact (det_orthogonalSumFin (standardLattice 2) bracket21213).trans
      (by rw [det_standardLattice, det_bracket21213]; rfl)

theorem dets_list4 : list4.map (fun L => L.gram.det) = [1, 2, 3] := by
  simp only [list4, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨det_standardLattice 7, (det_orthogonalSumFin (standardLattice 6) rootA1).trans
    (by rw [det_standardLattice, det_rootA1]; rfl),
    (det_orthogonalSumFin (standardLattice 5) rootA2).trans
    (by rw [det_standardLattice, det_rootA2]; rfl)⟩

theorem dets_list5 : list5.map (fun L => L.gram.det) = [1, 2] := by
  simp only [list5, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨det_standardLattice 8, (det_orthogonalSumFin (standardLattice 7) rootA1).trans
    (by rw [det_standardLattice, det_rootA1]; rfl)⟩

/-- `⟨1,1,1,1,3⟩ ≇ I₃ ⊥ A₂` (both of determinant 3). -/
theorem not_isometric_I4_3_I3A2 : ¬ (diagonalLatticeFin ![1, 1, 1, 1, 3]).Isometric
    (orthogonalSumFin (standardLattice 3) rootA2) :=
  not_isometric_of_units quadraticForm_ne_one_rootA2 (diagonalLatticeFin ![3])
    (isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)) (Isometric.refl _)
    (by norm_num)

/-- `⟨1,1,1,2,2⟩ ≇ I₂ ⊥ [2,1,2,1,2]` (both of determinant 4). -/
theorem not_isometric_I3_22_I2A3 :
    ¬ (diagonalLatticeFin ![1, 1, 1, 2, 2]).Isometric
    (orthogonalSumFin (standardLattice 2) bracket21212) :=
  not_isometric_of_units quadraticForm_ne_one_bracket21212 (diagonalLatticeFin ![2, 2])
    (isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)) (Isometric.refl _)
    (by norm_num)

/-- `⟨1,1,1,2,3⟩ ≇ ⟨1,1,2⟩ ⊥ A₂` (both of determinant 6). -/
theorem not_isometric_I3_23_I112A2 :
    ¬ (diagonalLatticeFin ![1, 1, 1, 2, 3]).Isometric
    (orthogonalSumFin (diagonalLatticeFin ![1, 1, 2]) rootA2) :=
  not_isometric_of_units quadraticForm_ne_one_2A2 (diagonalLatticeFin ![2, 3])
    (isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel))
    (isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)) (by norm_num)

/-- **The eleven lattices of `list2` are pairwise non-isometric.** -/
theorem list2_pairwise : list2.Pairwise fun L M => ¬ L.Isometric M := by
  have hd := dets_list2
  simp only [list2, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hd
  refine pairwise_of_dets ?_
  simp only [list2, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, d0, d1, d2, d3, d4, d5, d6, d7, d8,
    d9, d10]
  norm_num
  exact ⟨not_isometric_I4_3_I3A2, not_isometric_I3_22_I2A3, not_isometric_I3_23_I112A2⟩

/-- The eleven lattices of `list3` are pairwise non-isometric: a unit cancels. -/
theorem list3_pairwise : list3.Pairwise fun L M => ¬ L.Isometric M :=
  list2_pairwise.map _ fun _ _ h h' => h (isometric_of_lift h')

theorem list4_pairwise : list4.Pairwise fun L M => ¬ L.Isometric M := by
  have hd := dets_list4
  simp only [list4, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨d0, d1, d2⟩ := hd
  refine pairwise_of_dets ?_
  simp [list4, d0, d1, d2]

theorem list5_pairwise : list5.Pairwise fun L M => ¬ L.Isometric M := by
  have hd := dets_list5
  simp only [list5, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  obtain ⟨d0, d1⟩ := hd
  refine pairwise_of_dets ?_
  simp [list5, d0, d1]

/-! ### Counting classes -/

/-- The isometry classes of `n`-universal lattices of rank `u`. -/
def universalClasses (n u : ℕ) : Set (IsometryClass u) :=
  {c | ∃ L : GramLattice (Fin u), L.IsUniversal n ∧ c = IsometryClass.of L}

/-- With a classification by a list of pairwise non-isometric lattices, the number of classes is
the length of the list. -/
theorem ncard_universalClasses {n u : ℕ} {list : List (GramLattice (Fin u))}
    (h : ClassificationStatement n u list) (hp : list.Pairwise fun L M => ¬ L.Isometric M) :
    (universalClasses n u).ncard = list.length := by
  classical
  have hset : universalClasses n u = ↑(list.map (IsometryClass.of (n := u))).toFinset := by
    ext c
    simp only [universalClasses, Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map]
    constructor
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨M, hM, hLM⟩ := (h.2 L).mp hL
      exact ⟨M, hM, (IsometryClass.of_eq_of_iff.mpr hLM).symm⟩
    · rintro ⟨M, hM, rfl⟩
      exact ⟨M, (h.2 M).mpr ⟨M, hM, Isometric.refl _⟩, rfl⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
  exact hp.map _ fun L M hLM he => hLM (IsometryClass.of_eq_of_iff.mp he)

end Classification

end KimKimOh
