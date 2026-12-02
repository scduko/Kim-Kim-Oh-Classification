import KimKimOh.UniversalityCriteria.Main
import KimKimOh.Classification.Distinct

/-!
# The 2-universality criterion

The six binary tests `I₂`, `A₂`, `⟨3, 3⟩`, `⟨2, 3⟩`, `[2, 1, 3]`, `[2, 1, 4]` of Kim, Kim and Oh
(`testLattices2`, the first column of Table 1) form the unique minimal 2-criterion
(`criterion2_of`, from the 2-universality of the eleven quinary lattices of
`Classification.list2`, which is the classification for `n = 2`).

* **Sufficiency** (`represents_list2_of_tests`, Lemma 2.1 of *Minimal criteria for
  3-universality*). If `L` represents the six tests, then `⟨1⟩ ⊥ L`
  represents their unit lifts, so by §4 it contains `⟨1⟩ ⊥ N` for one of the eleven quinary lattices
  `N` (`represents_list3_of_rows`); a unit cancels (`represents_cancel_unit`), so `L ⊇ N`.
* **Necessity** (`exists_rank2_host`). For each test `B` some lattice represents exactly the binary
  lattices not isometric to `B`: split a unit off the lattice `⟨1⟩ ⊥ L` of `exists_testRow3_host`
  for the row of `⟨1⟩ ⊥ B`. A binary lattice `S` is represented by `L` exactly when `⟨1⟩ ⊥ S` is not
  on that row; the other members of the row have no unit (`noUnit_nonLift`), and `⟨1⟩ ⊥ S ≅ ⟨1⟩ ⊥ B`
  only if `S ≅ B` (`isometric_of_lift`).
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

set_option maxRecDepth 10000

/-! ### Lifts with and without a unit -/

/-- `⟨1⟩ ⊥ S` is not isometric to a lattice without a unit. -/
theorem not_isometric_unit_lift (S : GramLattice (Fin 2)) {M : GramLattice (Fin 3)} (hM : NoUnit M)
    (h : (orthogonalSumFin (standardLattice 1) S).Isometric M) : False := by
  have h1 : NoUnit ((standardLattice 1).orthogonalSum S) :=
    hM.of_isometric (h.symm.trans (isometric_orthogonalSumFin _ S).symm)
  refine h1 (Sum.elim (fun _ => 1) 0) ?_
  rw [orthogonalSum_quadraticForm, Sum.elim_comp_inl, Sum.elim_comp_inr, quadraticForm_zero,
      standard_quadraticForm]
  simp

/-! ### The unit lifts on the rows -/

/-- The index, among the fourteen tests, of the unit lift of the `i`-th binary test. -/
def liftIndex : Fin 6 → Fin 14 := ![0, 1, 2, 3, 7, 10]

/-- The tests that are not unit lifts. -/
def nonLift : List (Fin 14) := [4, 5, 6, 8, 9, 11, 12, 13]

theorem lift_isometric (i : Fin 6) :
    (tests (liftIndex i)).Isometric (orthogonalSumFin (standardLattice 1) (testLattices2 i)) := by
  fin_cases i
  · exact testI3_isometric'
  · exact testI1A2_isometric
  · exact test133_isometric
  · exact test123_isometric
  · exact test1_213_isometric
  · exact test1_214_isometric

theorem liftIndex_mem : ∀ i : Fin 6, liftIndex i ∈ rowIndex i := by decide

/-- A test of row `i` is the unit lift of the `i`-th binary test or is not a unit lift. -/
theorem testRow3_lift_or : ∀ i : Fin 6, ∀ a ∈ rowIndex i, a = liftIndex i ∨ a ∈ nonLift := by decide

theorem noUnit_test3_213 : NoUnit test3_213 :=
  quadraticForm_ne_one_of_check _ !![9, -3, 0; -3, 6, 0; 0, 0, 5] 15 (by norm_num)
    (by decide +kernel)
    (by decide +kernel) [[2, 1, 0], [1, 3, 0], [0, 0, 3]] (by decide +kernel) (by decide +kernel)

theorem noUnit_test3_313 : NoUnit test3_313 :=
  quadraticForm_ne_one_of_check _ !![8, 0, 0; 0, 9, -3; 0, -3, 9] 24 (by norm_num)
    (by decide +kernel)
    (by decide +kernel) [[3, 0, 0], [0, 3, 1], [0, 1, 3]] (by decide +kernel) (by decide +kernel)

theorem noUnit_testG334m : NoUnit testG334m :=
  quadraticForm_ne_one_of_check _ !![11, -5, -4; -5, 11, 4; -4, 4, 8] 24 (by norm_num)
    (by decide +kernel)
    (by decide +kernel) [[3, 1, 1], [1, 3, -1], [1, -1, 4]] (by decide +kernel)
    (by decide +kernel)

theorem noUnit_testG233 : NoUnit testG233 :=
  quadraticForm_ne_one_of_check _ !![8, 1, -3; 1, 5, -2; -3, -2, 6] 13 (by norm_num)
    (by decide +kernel)
    (by decide +kernel) [[2, 0, 1], [0, 3, 1], [1, 1, 3]] (by decide +kernel) (by decide +kernel)

theorem noUnit_test233 : NoUnit test233 :=
  quadraticForm_ne_one_of_check _ !![9, 0, 0; 0, 6, 0; 0, 0, 6] 18 (by norm_num) (by decide +kernel)
    (by decide +kernel) [[2, 0, 0], [0, 3, 0], [0, 0, 3]] (by decide +kernel) (by decide +kernel)

theorem noUnit_testG334 : NoUnit testG334 :=
  quadraticForm_ne_one_of_check _ !![11, -3, -2; -3, 11, -2; -2, -2, 8] 28 (by norm_num)
    (by decide +kernel)
    (by decide +kernel) [[3, 1, 1], [1, 3, 1], [1, 1, 4]] (by decide +kernel) (by decide +kernel)

theorem noUnit_testG344 : NoUnit testG344 :=
  quadraticForm_ne_one_of_check _ !![15, -3, -3; -3, 11, -2; -3, -2, 11] 39 (by norm_num)
    (by decide +kernel)
    (by decide +kernel) [[3, 1, 1], [1, 4, 1], [1, 1, 4]] (by decide +kernel) (by decide +kernel)

/-- **The tests of Table 1 other than the unit lifts have no vector of norm 1.** -/
theorem noUnit_nonLift : ∀ a ∈ nonLift, NoUnit (tests a) := by
  intro a ha
  simp only [nonLift, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noUnit_test3_213
  · exact noUnit_test3_313
  · exact noUnit_testG334m
  · exact noUnit_test2A2
  · exact noUnit_testG233
  · exact noUnit_test233
  · exact noUnit_testG334
  · exact noUnit_testG344

/-! ### Necessity -/

/-- `⟨1, 5, 5⟩`, of determinant 25: a ternary lattice with a unit on no row of Table 1. -/
def t155 : GramLattice (Fin 3) := ofGram3 1 5 5 0 0 0 (by decide) (by decide) (by decide)

theorem not_isometric_t155 (a : Fin 14) : ¬ t155.Isometric (tests a) := by
  intro h
  have hdet := Isometric.det_eq h
  rw [det_tests, t155, ofGram3_gram, det_rank3] at hdet
  have h25 : ∀ a : Fin 14, testDet a ≠ 25 := by decide
  exact h25 a (by rw [hdet]; norm_num)

/-- **For each binary test there is a lattice that represents exactly the binary lattices not
isometric to it.** -/
theorem exists_rank2_host (i : Fin 6) : ∃ (r : ℕ) (L : GramLattice (Fin r)),
    ∀ S : GramLattice (Fin 2), L.Represents S ↔ ¬ S.Isometric (testLattices2 i) := by
  obtain ⟨r', L', hL'⟩ := exists_testRow3_host i
  -- `L'` has a unit, which splits off
  have h0 : L'.Represents t155 := (hL' t155).mpr fun ⟨M, hM, hiso⟩ => by
    rw [testRowList3_eq] at hM
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hM
    exact not_isometric_t155 a hiso
  rw [represents_iff_vectors] at h0
  obtain ⟨x, hx⟩ := h0
  have hu : L'.quadraticForm (x 0) = 1 := hx 0 0
  obtain ⟨m, N, -, hisoN⟩ := split_unit L' hu
  refine ⟨m, N, fun S => ?_⟩
  have key : N.Represents S ↔ L'.Represents (orthogonalSumFin (standardLattice 1) S) := by
    constructor
    · intro h
      exact hisoN.represents.trans ((Represents.orthogonalSum_right (standardLattice 1) h).trans
        (isometric_orthogonalSumFin _ S).represents)
    · intro h
      exact represents_cancel_unit N S ((hisoN.symm.represents.trans h).trans
        (isometric_orthogonalSumFin _ S).symm.represents)
  rw [key, hL']
  refine not_congr ⟨?_, fun h => ?_⟩
  · rintro ⟨M, hM, hiso⟩
    rw [testRowList3_eq] at hM
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hM
    rcases testRow3_lift_or i a ha with rfl | hnon
    · exact isometric_of_lift (hiso.trans (lift_isometric i))
    · exact (not_isometric_unit_lift S (noUnit_nonLift a hnon) hiso).elim
  · refine ⟨tests (liftIndex i), ?_, (orthogonalSumFin_unit_isometric h).trans
      (lift_isometric i).symm⟩
    rw [testRowList3_eq]
    exact List.mem_map.mpr ⟨_, liftIndex_mem i, rfl⟩

/-! ### Sufficiency -/

/-- **A lattice representing the six binary tests contains one of the eleven 2-universal quinary
lattices** (Lemma 2.1 of *Minimal criteria for 3-universality*; Kim–Kim–Oh). -/
theorem represents_list2_of_tests {r : ℕ} (L : GramLattice (Fin r))
    (h : ∀ i, L.Represents (testLattices2 i)) : ∃ N ∈ Classification.list2, L.Represents N := by
  have hrow : ∀ i : Fin 6, ∃ T ∈ testRowList3 i,
      (orthogonalSumFin (standardLattice 1) L).Represents T := fun i => by
    refine ⟨tests (liftIndex i), ?_, ?_⟩
    · rw [testRowList3_eq]
      exact List.mem_map.mpr ⟨_, liftIndex_mem i, rfl⟩
    · exact ((isometric_orthogonalSumFin _ L).symm.represents.trans
        (Represents.orthogonalSum_right (standardLattice 1) (h i))).trans
        ((isometric_orthogonalSumFin _ _).represents.trans (lift_isometric i).symm.represents)
  obtain ⟨M, hM, hrep⟩ := represents_list3_of_rows _ hrow
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
  exact ⟨N, hN, represents_cancel_unit L N
    (((isometric_orthogonalSumFin _ L).represents.trans hrep).trans
    (isometric_orthogonalSumFin _ N).symm.represents)⟩

/-! ### The six tests are distinct -/

/-- The determinants of the binary tests. -/
def testDeterminants2 : Fin 6 → ℤ := ![1, 3, 9, 6, 5, 7]

theorem det_testLattices2 (i : Fin 6) : (testLattices2 i).gram.det = testDeterminants2 i := by
  fin_cases i <;> (rw [det_fin_two]; decide +kernel)

theorem isometryClass_testLattices2_injective :
    Function.Injective fun i => IsometryClass.of (testLattices2 i) := by
  intro i j h
  have hdet := Isometric.det_eq (IsometryClass.of_eq_of_iff.mp h)
  rw [det_testLattices2, det_testLattices2] at hdet
  have hinj : ∀ i j : Fin 6, testDeterminants2 j = testDeterminants2 i → i = j := by decide
  exact hinj i j hdet

/-! ### The criterion -/

/-- **The 2-universality criterion**, from the 2-universality of the eleven lattices of
`Classification.list2`. -/
theorem criterion2_of (hU : ∀ N ∈ Classification.list2, N.IsUniversal 2) :
    Criterion2Statement := by
  have crit : ∀ C : Set (IsometryClass 2), IsCriterionSet 2 C ↔ ∀ i,
      IsometryClass.of (testLattices2 i) ∈ C := by
    intro C
    constructor
    · intro hC i
      by_contra hne
      obtain ⟨r, L, hL⟩ := exists_rank2_host i
      have hLU : L.IsUniversal 2 := hC r L fun c hc => by
        obtain ⟨S, rfl⟩ := IsometryClass.exists_eq_of c
        exact (hL S).mpr fun hiso => hne (IsometryClass.of_eq_of_iff.mpr hiso ▸ hc)
      exact (hL (testLattices2 i)).mp (hLU le_rfl _) (Isometric.refl _)
    · intro h r L hL
      obtain ⟨N, hN, hrep⟩ := represents_list2_of_tests L fun i => hL _ (h i)
      exact fun s hs S => hrep.trans (hU N hN hs S)
  have hsix : IsCriterionSet 2 (Set.range fun i => IsometryClass.of (testLattices2 i)) :=
    (crit _).mpr fun i => Set.mem_range_self i
  refine ⟨crit, isometryClass_testLattices2_injective, fun S => ⟨fun hmin => ?_, ?_⟩⟩
  · have hsub : (Set.range fun i => IsometryClass.of (testLattices2 i)) ⊆ S := by
      rintro _ ⟨i, rfl⟩
      exact (crit S).mp hmin.1 i
    exact Set.Subset.antisymm (hmin.2 hsix hsub) hsub
  · rintro rfl
    refine ⟨hsix, fun C hC _ => ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (crit C).mp hC i

end UniversalityCriteria

end KimKimOh
