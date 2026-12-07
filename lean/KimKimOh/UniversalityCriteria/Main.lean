import KimKimOh.UniversalityCriteria.Distinct
import KimKimOh.UniversalityCriteria.Statement
import KimKimOh.UniversalityCriteria.Universal

/-!
# Theorem 1.1, Corollary 5.1 and Proposition 2.2

From the 3-universality of the eleven lattices of `Classification.list3` (hypothesis `hU`; it is
`Classification.isUniversal_list3`, see `UniversalityCriteria/Theorems.lean`):

* `minimalCriteria3_of`: Theorem 1.1 (`MinimalCriteria3Statement`). Sufficiency is
  `universal_of_rows` (§4); necessity is `exists_testRow3_host` (§3, Lemmas 3.1 and 3.2, with the
  universal complement of `UniversalityCriteria/Universal.lean`) and does not use `hU`; the rows are
  disjoint and the selections number 48 by `tests_injective`.
* `mem_of_isCriterion`: Lemma 3.1, and the same for `⟨1, 3, 3⟩`.
* `exceptionalSets3_of`: Corollary 5.1 (`ExceptionalSets3Statement`).
* `isUniversal_3_iff`, `represents_list3_of_isUniversal`: Proposition 2.2.
-/

namespace KimKimOh

open Matrix GramLattice

namespace UniversalityCriteria

set_option maxRecDepth 10000

/-! ### Rows -/

theorem mem_testRow3 {i : Fin 6} {c : (IsometryClass 3)} : c ∈ testRow3 i ↔ ∃ a ∈ rowIndex i,
    c = IsometryClass.of (tests a) := by
  simp only [testRow3, Set.mem_ofPred_eq, testRowList3_eq, List.mem_map]
  constructor
  · rintro ⟨M, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

theorem testRow3_nonempty (i : Fin 6) : (testRow3 i).Nonempty := by
  fin_cases i
  · exact ⟨_, mem_testRow3.mpr ⟨0, by decide, rfl⟩⟩
  · exact ⟨_, mem_testRow3.mpr ⟨1, by decide, rfl⟩⟩
  · exact ⟨_, mem_testRow3.mpr ⟨2, by decide, rfl⟩⟩
  · exact ⟨_, mem_testRow3.mpr ⟨3, by decide, rfl⟩⟩
  · exact ⟨_, mem_testRow3.mpr ⟨7, by decide, rfl⟩⟩
  · exact ⟨_, mem_testRow3.mpr ⟨10, by decide, rfl⟩⟩

/-- The class of a test determines its index. -/
theorem isometryClass_tests_injective : Function.Injective fun a => IsometryClass.of (tests a) :=
  fun a b h => tests_injective a b (IsometryClass.of_eq_of_iff.mp h)

/-- **The six rows are pairwise disjoint.** -/
theorem testRow3_disjoint {i j : Fin 6} (hij : i ≠ j) : Disjoint (testRow3 i) (testRow3 j) := by
  rw [Set.disjoint_left]
  intro c hi hj
  obtain ⟨a, ha, rfl⟩ := mem_testRow3.mp hi
  obtain ⟨b, hb, hab⟩ := mem_testRow3.mp hj
  obtain rfl := isometryClass_tests_injective hab
  exact hij (rowIndex_disjoint i j a ha hb)

/-- A row with the single index `a` is the class of `tests a`. -/
theorem testRow3_eq_singleton {i : Fin 6} {a : Fin 14} (h : rowIndex i = [a]) :
    testRow3 i = {IsometryClass.of (tests a)} := by
  ext c
  simp [mem_testRow3, h]

/-- Row 1 is `I₃`. -/
theorem testRow3_0_eq : testRow3 0 = {IsometryClass.of testI3} := testRow3_eq_singleton (a := 0) rfl

/-- Row 2 is `⟨1⟩ ⊥ A₂`. -/
theorem testRow3_1_eq : testRow3 1 = {IsometryClass.of testI1A2} :=
  testRow3_eq_singleton (a := 1) rfl

/-- Row 3 is `⟨1, 3, 3⟩`. -/
theorem testRow3_2_eq : testRow3 2 = {IsometryClass.of test133} :=
  testRow3_eq_singleton (a := 2) rfl

/-! ### Theorem 1.1: criteria -/

/-- **Sufficiency.** A set of classes meeting every row is a criterion. -/
theorem isCriterion_of_meets (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3)
    {C : Set (IsometryClass 3)}
    (h : ∀ i, (C ∩ testRow3 i).Nonempty) : IsCriterionSet 3 C := by
  intro r L hL
  refine universal_of_rows hU L fun i => ?_
  obtain ⟨c, hcC, M, hM, rfl⟩ := h i
  exact ⟨M, hM, hL _ hcC⟩

/-- **Necessity.** A criterion meets every row: otherwise the lattice of `exists_testRow3_host`,
whose exceptions are exactly the row, represents the criterion and is not 3-universal. -/
theorem meets_of_isCriterion {C : Set (IsometryClass 3)} (hC : IsCriterionSet 3 C) (i : Fin 6) :
    (C ∩ testRow3 i).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨r, L, hL⟩ := exists_testRow3_host i
  have hLU : L.IsUniversal 3 := hC r L fun c hc => by
    obtain ⟨T, rfl⟩ := IsometryClass.exists_eq_of c
    refine (hL T).mpr fun ⟨M, hM, hiso⟩ => ?_
    have h1 : IsometryClass.of T ∈ C ∩ testRow3 i :=
        ⟨hc, M, hM, IsometryClass.of_eq_of_iff.mpr hiso⟩
    rw [hne] at h1
    exact h1
  obtain ⟨c, M, hM, -⟩ := testRow3_nonempty i
  exact (hL M).mp (hLU le_rfl M) ⟨M, hM, Isometric.refl M⟩

/-- **Lemma 3.1 and row 3.** Every 3-criterion contains `I₃`, `⟨1⟩ ⊥ A₂` and `⟨1, 3, 3⟩`. -/
theorem mem_of_isCriterion {C : Set (IsometryClass 3)} (hC : IsCriterionSet 3 C) :
    IsometryClass.of testI3 ∈ C ∧ IsometryClass.of testI1A2 ∈ C ∧ IsometryClass.of test133 ∈ C := by
  obtain ⟨c₀, h₀, h₀'⟩ := meets_of_isCriterion hC 0
  obtain ⟨c₁, h₁, h₁'⟩ := meets_of_isCriterion hC 1
  obtain ⟨c₂, h₂, h₂'⟩ := meets_of_isCriterion hC 2
  rw [testRow3_0_eq, Set.mem_singleton_iff] at h₀'
  rw [testRow3_1_eq, Set.mem_singleton_iff] at h₁'
  rw [testRow3_2_eq, Set.mem_singleton_iff] at h₂'
  exact ⟨h₀' ▸ h₀, h₁' ▸ h₁, h₂' ▸ h₂⟩

/-- **The compulsory test lattices** (Theorem 1.1): a class lies in every 3-criterion set exactly
when it is `I₃`, `⟨1⟩ ⊥ A₂` or `⟨1, 3, 3⟩`. The complement of a compulsory class `c` is not a
criterion, so it misses a row, which is then `{c}`; the rows with more than one class are
excluded by the distinctness of the tests. -/
theorem isCompulsory_3_iff (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3)
    (c : IsometryClass 3) :
    IsCompulsory 3 c ↔ c = .of testI3 ∨ c = .of testI1A2 ∨ c = .of test133 := by
  constructor
  · intro hc
    obtain ⟨i, hi⟩ : ∃ i, ¬ ({c}ᶜ ∩ testRow3 i).Nonempty := by
      by_contra h
      push Not at h
      exact hc _ (isCriterion_of_meets hU h) rfl
    have key : ∀ a ∈ rowIndex i, IsometryClass.of (tests a) = c := fun a ha => by
      by_contra hne
      exact hi ⟨_, hne, mem_testRow3.mpr ⟨a, ha, rfl⟩⟩
    have two : ∀ a ∈ rowIndex i, ∀ b ∈ rowIndex i, a = b := fun a ha b hb =>
      isometryClass_tests_injective ((key a ha).trans (key b hb).symm)
    fin_cases i
    · exact Or.inl (key 0 (by decide)).symm
    · exact Or.inr (Or.inl (key 1 (by decide)).symm)
    · exact Or.inr (Or.inr (key 2 (by decide)).symm)
    · exact absurd (two 3 (by decide) 4 (by decide)) (by decide)
    · exact absurd (two 7 (by decide) 8 (by decide)) (by decide)
    · exact absurd (two 10 (by decide) 11 (by decide)) (by decide)
  · rintro (rfl | rfl | rfl) C hC
    · exact (mem_of_isCriterion hC).1
    · exact (mem_of_isCriterion hC).2.1
    · exact (mem_of_isCriterion hC).2.2

/-! ### Theorem 1.1: minimal criteria -/

/-- A selection of one class from each row is a minimal criterion. -/
theorem IsTestSelection3.minimal (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3)
    {S : Set (IsometryClass 3)}
    (hS : IsTestSelection3 S) : Minimal (IsCriterionSet 3) S := by
  obtain ⟨f, hf, rfl⟩ := hS
  refine ⟨isCriterion_of_meets hU fun i => ⟨f i, Set.mem_range_self i, hf i⟩, fun C hC hCS => ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hcC, hci⟩ := meets_of_isCriterion hC i
  obtain ⟨j, rfl⟩ := hCS hcC
  have hji : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (testRow3_disjoint hne) (hf j) hci
  subst hji
  exact hcC

/-- A minimal criterion is a selection of one class from each row. -/
theorem isSelection_of_minimal (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3)
    {C : Set (IsometryClass 3)}
    (hmin : Minimal (IsCriterionSet 3) C) : IsTestSelection3 C := by
  choose f hf using meets_of_isCriterion hmin.1
  have hS : IsTestSelection3 (Set.range f) := ⟨f, fun i => (hf i).2, rfl⟩
  have hsub : Set.range f ⊆ C := by
    rintro _ ⟨i, rfl⟩
    exact (hf i).1
  exact ⟨f, fun i => (hf i).2, Set.Subset.antisymm (hmin.2 (hS.minimal hU).1 hsub) hsub⟩

/-! ### Theorem 1.1: the count -/

/-- A choice of one index in each row. -/
abbrev Choice : Type := (i : Fin 6) → {a : Fin 14 // a ∈ rowIndex i}

/-- The set of classes of a choice. -/
def selOf (g : Choice) : Set (IsometryClass 3) :=
  Set.range fun i => IsometryClass.of (tests (g i).1)

theorem isSelection_iff {S : Set (IsometryClass 3)} : IsTestSelection3 S ↔ ∃ g : Choice,
    S = selOf g := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose a ha hfa using fun i => mem_testRow3.mp (hf i)
    refine ⟨fun i => ⟨a i, ha i⟩, ?_⟩
    have : f = fun i => IsometryClass.of (tests (a i)) := funext hfa
    rw [this]
    rfl
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => IsometryClass.of (tests (g i).1),
        fun i => mem_testRow3.mpr ⟨(g i).1, (g i).2, rfl⟩, rfl⟩

theorem selOf_injective : Function.Injective selOf := by
  intro g g' h
  funext i
  apply Subtype.ext
  have h1 : IsometryClass.of (tests (g i).1) ∈ selOf g' := h ▸ Set.mem_range_self i
  obtain ⟨j, hj⟩ := h1
  have h2 : (g' j).1 = (g i).1 := isometryClass_tests_injective hj
  have hji : j = i := rowIndex_disjoint j i (g' j).1 (g' j).2 (h2 ▸ (g i).2)
  subst hji
  exact h2.symm

theorem card_choice : Fintype.card Choice = 48 := by
  rw [Fintype.card_pi]
  decide

/-- **There are exactly 48 selections of one class from each row.** -/
theorem ncard_selections : {S : Set (IsometryClass 3) | IsTestSelection3 S}.ncard = 48 := by
  have h : {S : Set (IsometryClass 3) | IsTestSelection3 S} = selOf '' Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, isSelection_iff, eq_comm]
  rw [h, Set.ncard_image_of_injective _ selOf_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_choice]

/-- **Theorem 1.1**, from the 3-universality of the eleven lattices of `Classification.list3`. -/
theorem minimalCriteria3_of (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3) :
    MinimalCriteria3Statement where
  criterion_iff _ := ⟨fun hC => meets_of_isCriterion hC, fun h => isCriterion_of_meets hU h⟩
  disjoint _ _ hij := testRow3_disjoint hij
  compulsory_iff c := isCompulsory_3_iff hU c
  minimal_iff _ := ⟨fun hmin => isSelection_of_minimal hU hmin, fun hS => hS.minimal hU⟩
  card := ncard_selections

/-! ### Corollary 5.1: exceptional sets -/

/-- A lattice is 3-universal exactly when its exceptional set is empty. -/
theorem isUniversal_iff_exceptionalSet {r : ℕ} (L : GramLattice (Fin r)) :
    L.IsUniversal 3 ↔ exceptionalSet 3 L = ∅ := by
  constructor
  · intro hL
    rw [Set.eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨T, rfl⟩ := IsometryClass.exists_eq_of c
    exact hc (hL le_rfl T)
  · intro h
    refine isUniversal_of_rank L 3 fun S => ?_
    by_contra hS
    have : IsometryClass.of S ∈ exceptionalSet 3 L := hS
    rw [h] at this
    exact this

/-- The exceptional set of a lattice that is not 3-universal contains a row. -/
theorem exists_testRow3_subset_exceptionalSet
    (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3) {r : ℕ}
    (L : GramLattice (Fin r)) (hL : ¬ L.IsUniversal 3) : ∃ i, testRow3 i ⊆ exceptionalSet 3 L := by
  by_contra hno
  push Not at hno
  refine hL (universal_of_rows hU L fun i => ?_)
  obtain ⟨c, ⟨M, hM, rfl⟩, hcE⟩ := Set.not_subset.mp (hno i)
  exact ⟨M, hM, not_not.mp hcE⟩

/-- **Each row is the exceptional set of a lattice** (`exists_testRow3_host`). -/
theorem testRow3_isExceptional (i : Fin 6) : IsExceptionalSet 3 (testRow3 i) := by
  obtain ⟨r, L, hL⟩ := exists_testRow3_host i
  refine ⟨r, L, ?_⟩
  ext c
  obtain ⟨T, rfl⟩ := IsometryClass.exists_eq_of c
  show ¬ L.Represents T ↔ IsometryClass.of T ∈ testRow3 i
  rw [hL T, not_not]
  constructor
  · rintro ⟨M, hM, hiso⟩
    exact ⟨M, hM, IsometryClass.of_eq_of_iff.mpr hiso⟩
  · rintro ⟨M, hM, h⟩
    exact ⟨M, hM, IsometryClass.of_eq_of_iff.mp h⟩

/-- **Corollary 5.1**, from the 3-universality of the eleven lattices of `Classification.list3`. -/
theorem exceptionalSets3_of (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3) :
    ExceptionalSets3Statement where
  row_subset _ L hL := exists_testRow3_subset_exceptionalSet hU L hL
  row_exceptional := testRow3_isExceptional
  minimal_iff E := by
    constructor
    · rintro ⟨⟨⟨r, L, rfl⟩, hne⟩, hmin⟩
      have hL : ¬ L.IsUniversal 3 := fun hL => by
        rw [(isUniversal_iff_exceptionalSet L).mp hL] at hne
        exact Set.not_nonempty_empty hne
      obtain ⟨i, hi⟩ := exists_testRow3_subset_exceptionalSet hU L hL
      exact ⟨i, Set.Subset.antisymm (hmin ⟨testRow3_isExceptional i, testRow3_nonempty i⟩ hi) hi⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨testRow3_isExceptional i, testRow3_nonempty i⟩, ?_⟩
      rintro E' ⟨⟨r, L, rfl⟩, hne⟩ hsub
      have hL : ¬ L.IsUniversal 3 := fun hL => by
        rw [(isUniversal_iff_exceptionalSet L).mp hL] at hne
        exact Set.not_nonempty_empty hne
      obtain ⟨j, hj⟩ := exists_testRow3_subset_exceptionalSet hU L hL
      have hji : j = i := by
        by_contra hne'
        obtain ⟨c, hc⟩ := testRow3_nonempty j
        exact Set.disjoint_left.mp (testRow3_disjoint hne') hc (hsub (hj hc))
      subst hji
      exact hj
  sole_iff c := by
    constructor
    · rintro ⟨r, L, h⟩
      have hL : ¬ L.IsUniversal 3 := fun hL => by
        rw [(isUniversal_iff_exceptionalSet L).mp hL] at h
        exact Set.singleton_ne_empty c h.symm
      obtain ⟨i, hi⟩ := exists_testRow3_subset_exceptionalSet hU L hL
      rw [h] at hi
      have key : ∀ a ∈ rowIndex i, IsometryClass.of (tests a) = c := fun a ha =>
        Set.mem_singleton_iff.mp (hi (mem_testRow3.mpr ⟨a, ha, rfl⟩))
      have two : ∀ a b : Fin 14, a ∈ rowIndex i → b ∈ rowIndex i → a = b := fun a b ha hb =>
        isometryClass_tests_injective ((key a ha).trans (key b hb).symm)
      fin_cases i
      · exact Or.inl (key 0 (by decide)).symm
      · exact Or.inr (Or.inl (key 1 (by decide)).symm)
      · exact Or.inr (Or.inr (key 2 (by decide)).symm)
      · exact absurd (two 3 4 (by decide) (by decide)) (by decide)
      · exact absurd (two 7 8 (by decide) (by decide)) (by decide)
      · exact absurd (two 10 11 (by decide) (by decide)) (by decide)
    · rintro (rfl | rfl | rfl)
      · exact testRow3_0_eq ▸ testRow3_isExceptional 0
      · exact testRow3_1_eq ▸ testRow3_isExceptional 1
      · exact testRow3_2_eq ▸ testRow3_isExceptional 2

/-! ### Proposition 2.2: unit lifts -/

theorem testI3_isometric' : testI3.Isometric
    (orthogonalSumFin (standardLattice 1) (standardLattice 2)) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

theorem test123_isometric : test123.Isometric (orthogonalSumFin (standardLattice 1) diagonal23) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

theorem test1_213_isometric : test1_213.Isometric
    (orthogonalSumFin (standardLattice 1) bracket213) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

theorem test1_214_isometric : test1_214.Isometric
    (orthogonalSumFin (standardLattice 1) bracket214) :=
  isometric_of_matrices _ _ 1 1 (by decide +kernel) (by decide +kernel)

/-- `⟨1⟩ ⊥ M` represents the unit lift `⟨1⟩ ⊥ B` of a binary lattice `B` represented by `M`. -/
theorem represents_lift {m : ℕ} (M : GramLattice (Fin m)) (hM : M.IsUniversal 2)
    {T : GramLattice (Fin 3)}
    {B : GramLattice (Fin 2)} (hT : T.Isometric (orthogonalSumFin (standardLattice 1) B)) :
    ((standardLattice 1).orthogonalSum M).Represents T :=
  ((Represents.orthogonalSum_right (standardLattice 1) (hM le_rfl B)).trans
    (isometric_orthogonalSumFin (standardLattice 1) B).represents).trans hT.symm.represents

/-- **Proposition 2.2.** A lattice is 3-universal if and only if it is `⟨1⟩ ⊥ M` with `M`
2-universal. -/
theorem isUniversal_3_iff (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3) {r : ℕ}
    (L : GramLattice (Fin r)) : L.IsUniversal 3 ↔
      ∃ (m : ℕ) (M : GramLattice (Fin m)), M.IsUniversal 2 ∧
        L.Isometric ((standardLattice 1).orthogonalSum M) := by
  constructor
  · intro hL
    obtain ⟨m, N, -, hN, hiso⟩ := complement_universal (by norm_num) L hL
    exact ⟨m, N, hN, hiso⟩
  · rintro ⟨m, M, hM, hiso⟩
    refine universal_of_rows hU L fun i => ?_
    have lift : ∀ {T : GramLattice (Fin 3)} {B : GramLattice (Fin 2)},
        T.Isometric (orthogonalSumFin (standardLattice 1) B) → L.Represents T := fun hT =>
      hiso.represents.trans (represents_lift M hM hT)
    fin_cases i
    · exact ⟨testI3, by simp [testRowList3, testRow3_1], lift testI3_isometric'⟩
    · exact ⟨testI1A2, by simp [testRowList3, testRow3_2], lift testI1A2_isometric⟩
    · exact ⟨test133, by simp [testRowList3, testRow3_3], lift test133_isometric⟩
    · exact ⟨test123, by simp [testRowList3, testRow3_4], lift test123_isometric⟩
    · exact ⟨test1_213, by simp [testRowList3, testRow3_5], lift test1_213_isometric⟩
    · exact ⟨test1_214, by simp [testRowList3, testRow3_6], lift test1_214_isometric⟩

/-- **Proposition 2.2.** Every 3-universal lattice contains a 3-universal lattice of rank 6, one
of the eleven lattices of `Classification.list3`. -/
theorem represents_list3_of_isUniversal {r : ℕ} (L : GramLattice (Fin r))
    (hL : L.IsUniversal 3) : ∃ M ∈ Classification.list3, L.Represents M := by
  refine represents_list3_of_rows L fun i => ?_
  obtain ⟨c, M, hM, -⟩ := testRow3_nonempty i
  exact ⟨M, hM, hL le_rfl M⟩

/-- The six unit lifts form a 3-criterion (§2). -/
theorem unitLifts_isCriterion (hU : ∀ M ∈ Classification.list3, M.IsUniversal 3) :
    IsCriterionSet 3 {IsometryClass.of testI3, IsometryClass.of testI1A2, IsometryClass.of test133,
    IsometryClass.of test123, IsometryClass.of test1_213, IsometryClass.of test1_214} := by
  refine isCriterion_of_meets hU fun i => ?_
  fin_cases i
  · exact ⟨IsometryClass.of testI3, by simp, mem_testRow3.mpr ⟨0, by decide, rfl⟩⟩
  · exact ⟨IsometryClass.of testI1A2, by simp, mem_testRow3.mpr ⟨1, by decide, rfl⟩⟩
  · exact ⟨IsometryClass.of test133, by simp, mem_testRow3.mpr ⟨2, by decide, rfl⟩⟩
  · exact ⟨IsometryClass.of test123, by simp, mem_testRow3.mpr ⟨3, by decide, rfl⟩⟩
  · exact ⟨IsometryClass.of test1_213, by simp, mem_testRow3.mpr ⟨7, by decide, rfl⟩⟩
  · exact ⟨IsometryClass.of test1_214, by simp, mem_testRow3.mpr ⟨10, by decide, rfl⟩⟩

end UniversalityCriteria

end KimKimOh
