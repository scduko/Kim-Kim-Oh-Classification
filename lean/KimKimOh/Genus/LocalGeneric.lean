import KimKimOh.Local.Rank2
import KimKimOh.Local.PrecisionP

/-!
# Local representations of binaries by a quinary host: generic criteria

For a quinary host `G` (a symmetric integer matrix on `Fin 5`) and binaries `C`:

* `rank2_two_of_table`: at 2, from a table over the residue classes of `C` modulo `(8, 4, 8)`
  holding a witness `X`, `Y` with `Xᵀ G X ≡ C` and `Xᵀ G Y ≡ 1 (mod 2)` (the dyadic Hensel lemma,
  `hensel_two`), or the direction of an integral superlattice of index 2 (induction on the
  determinant, as in `LocalRank2.rank2_two`).
* `rank2_seed_of_table`: at an odd prime `p`, from seeds modulo `p` (`Xᵀ G X ≡ C`, `Y G X ≡ 1`)
  for the classes `C ≢ 0 (mod p)`.
* `rank2_odd_of_tables`: at an odd prime `p` dividing `det G` once, the seeds above for
  `C ≢ 0 (mod p)`; for `C ≡ 0 (mod p)`, witnesses `X`, `Y` in a sublattice `J = Pᵀ G P` with
  `J E = p`: `Xᵀ J X ≡ C (mod p²)`, `Xᵀ Y ≡ 1 (mod p)` (`precision_witness`, from
  `locallyRepresents_of_precision_odd`), indexed by `C/p` modulo `p`, or an integral superlattice
  of index `p`.
* `rank2_large_of_hostForm`: at an odd prime `p` dividing none of the invariants of a sublattice
  `hostForm α s q r` of `G`: `C ⊥ ⟨α (sr - q²)⟩` has a diagonal entry in the square class of the
  determinant (`square_of_hostForm'`, the square criterion of `lem:functional`).
* `locallyRepresents_rank_le_2`: from the binaries to every lattice of rank at most 2.
-/

open Matrix

namespace KimKimOh.LocalGeneric

open Local LocalRank2 Local.OddPrime Local.PrecisionP

/-! ### `p = 2` -/

/-- The test at 2 for a host `G`: a witness (tag 0), or a superlattice direction. -/
abbrev check2 (G : Matrix (Fin 5) (Fin 5) ℤ) : ℤ → ℤ → ℤ → ℕ × List ℤ × List ℤ → Bool :=
  rank2Check2 G G

/-- **Binaries at 2 from a table.** -/
theorem rank2_two_of_table (G : Matrix (Fin 5) (Fin 5) ℤ) (hG : Gᵀ = G)
    (w : List (ℕ × List ℤ × List ℤ))
    (hw : ∀ a : ℕ, a < 8 → ∀ b : ℕ, b < 4 → ∀ c : ℕ, c < 8 →
      check2 G a b c (w.getD (32 * a + 8 * b + c) (0, [], [])) = true) :
    ∀ (n : ℕ) (C : Matrix (Fin 2) (Fin 2) ℤ), Cᵀ = C → C.det.toNat = n → 0 < C.det →
      LocallyRepresents G C 2 :=
  rank2_two_of_witnesses G G G w hw fun X Y hY C hC h4 h8 => hensel_two G hG C hC X Y h4 h8 hY

def matrix25 (l : List ℤ) : Matrix (Fin 2) (Fin 5) ℤ :=
  Matrix.of fun i j => l.getD (5 * i.val + j.val) 0

/-- The test of a seed modulo `p`: `Xᵀ G X ≡ [[a, b], [b, c]]` and `Y G X ≡ 1 (mod p)`. -/
def checkSeed (G : Matrix (Fin 5) (Fin 5) ℤ) (p : ℤ) (a b c : ℤ) (w : List ℤ × List ℤ) : Bool :=
  decide (∀ i j, ((matrix52 w.1)ᵀ * G * matrix52 w.1 - rank2 a b c) i j % p = 0) &&
    decide (∀ i j, (matrix25 w.2 * G * matrix52 w.1 - (1 : Matrix (Fin 2) (Fin 2) ℤ)) i j % p = 0)

/-- **Binaries `C ≢ 0 (mod p)` at an odd prime `p`, from seeds.** -/
theorem rank2_seed_of_table (G : Matrix (Fin 5) (Fin 5) ℤ) (hG : Gᵀ = G) (p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (w : List (List ℤ × List ℤ))
    (hw : ∀ a : ℕ, a < p → ∀ b : ℕ, b < p → ∀ c : ℕ, c < p → (a == 0 && b == 0 && c == 0) = false →
      checkSeed G p a b c (w.getD (p * p * a + p * b + c) ([], [])) = true)
    (C : Matrix (Fin 2) (Fin 2) ℤ) (hC : Cᵀ = C)
    (hC0 : ¬ ((p : ℤ) ∣ C 0 0 ∧ (p : ℤ) ∣ C 0 1 ∧ (p : ℤ) ∣ C 1 1)) : LocallyRepresents G C p := by
  have hs : C 1 0 = C 0 1 := by simpa using congrFun (congrFun hC 0) 1
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨a, ha, hap⟩ := exists_natCast_eq_emod (C 0 0) p hp0
  obtain ⟨b, hb, hbp⟩ := exists_natCast_eq_emod (C 0 1) p hp0
  obtain ⟨c, hc, hcp⟩ := exists_natCast_eq_emod (C 1 1) p hp0
  have hnz : (a == 0 && b == 0 && c == 0) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    apply hC0
    refine ⟨Int.dvd_of_emod_eq_zero ?_, Int.dvd_of_emod_eq_zero ?_,
        Int.dvd_of_emod_eq_zero ?_⟩ <;> omega
  have hk := hw a (by exact_mod_cast hap) b (by exact_mod_cast hbp) c (by exact_mod_cast hcp) hnz
  set e := w.getD (p * p * a + p * b + c) ([], [])
  simp only [checkSeed, Bool.and_eq_true, decide_eq_true_eq] at hk
  rw [ha, hb, hc] at hk
  obtain ⟨hX', hY'⟩ := hk
  have hX : ∀ i j, (p : ℤ) ∣ ((matrix52 e.1)ᵀ * G * matrix52 e.1 - C) i j := by
    intro i j
    have h1 := Int.dvd_of_emod_eq_zero (hX' i j)
    have h2 : (p : ℤ) ∣ (rank2 (C 0 0 % p) (C 0 1 % p) (C 1 1 % p) - C) i j := by
      fin_cases i <;> fin_cases j <;> simp [rank2, hs] <;>
        exact Int.dvd_of_emod_eq_zero
            (by rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]; simp)
    have := dvd_add h1 h2
    simpa only [Matrix.sub_apply, sub_add_sub_cancel] using this
  have hY : ∀ i j, (p : ℤ) ∣ (matrix25 e.2 * G * matrix52 e.1 -
      (1 : Matrix (Fin 2) (Fin 2) ℤ)) i j :=
    fun i j => Int.dvd_of_emod_eq_zero (hY' i j)
  have := Fact.mk hp
  refine locallyRepresents_of_seed hp2 hG hC
    ⟨(matrix52 e.1).map (Int.castRingHom (ZMod p)),
    (matrix25 e.2).map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    exact OddPrime.dvd_sub_iff_map_eq.mp hX
  · rw [← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_one (Int.castRingHom (ZMod p)) (map_zero _) (map_one _)]
    exact OddPrime.dvd_sub_iff_map_eq.mp hY

/-! ### Odd primes: `C ≡ 0 (mod p)` -/

/-- The test of a precision witness: `Xᵀ J X ≡ p [[a, b], [b, c]] (mod p²)`, `Xᵀ Y ≡ 1 (mod p)`. -/
def checkPrec (J : Matrix (Fin 5) (Fin 5) ℤ) (p : ℤ) (a b c : ℤ) (w : List ℤ × List ℤ) : Bool :=
  decide (∀ i j, (p • rank2 a b c - (matrix52 w.1)ᵀ * J * matrix52 w.1) i j % (p * p) = 0) &&
    decide (∀ i j, ((matrix52 w.1)ᵀ * matrix52 w.2 - (1 : Matrix (Fin 2) (Fin 2) ℤ)) i j % p = 0)

/-- **One precision witness.** If `C = p [[x, y], [y, z]]` and `X`, `Y` pass `checkPrec` for the
residues of `x, y, z` modulo `p`, in a sublattice `J = Pᵀ G P` with `J E = p`, then `G`
represents `C` over `ℤ_p`. -/
theorem precision_witness (G J P : Matrix (Fin 5) (Fin 5) ℤ) (hJ : Jᵀ = J) (hP : Pᵀ * G * P = J)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hE : ∀ K : ℕ, ∃ E : Matrix (Fin 5) (Fin 5) (ZMod (p ^ K)), Eᵀ = E ∧
      J.map (Int.castRingHom (ZMod (p ^ K))) * E = (p : ZMod (p ^ K)) • 1)
    (C : Matrix (Fin 2) (Fin 2) ℤ) (hC : Cᵀ = C) (x y z : ℤ) (hx : C 0 0 = p * x)
        (hy : C 0 1 = p * y)
    (hz : C 1 1 = p * z) (w : List ℤ × List ℤ)
        (hk : checkPrec J p (x % p) (y % p) (z % p) w = true) :
    LocallyRepresents G C p := by
  have hs : C 1 0 = C 0 1 := by simpa using congrFun (congrFun hC 0) 1
  simp only [checkPrec, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hX', hY'⟩ := hk
  refine .of_host P hP (locallyRepresents_of_precision_odd p hp hp2 J hJ hE (matrix52 w.1)
    (matrix52 w.2)
    (fun i j => Int.dvd_of_emod_eq_zero (hY' i j)) C hC fun i j => ?_)
  have h1 : (p : ℤ) ^ 2 ∣ ((p : ℤ) • rank2 (x % p) (y % p) (z % p) -
      (matrix52 w.1)ᵀ * J * matrix52 w.1) i j := by
    rw [sq]; exact Int.dvd_of_emod_eq_zero (hX' i j)
  have h2 : (p : ℤ) ^ 2 ∣ (C - (p : ℤ) • rank2 (x % p) (y % p) (z % p)) i j := by
    have hmod : ∀ t : ℤ, (p : ℤ) ^ 2 ∣ p * t - p * (t % p) := fun t => by
      rw [← mul_sub, sq]
      exact mul_dvd_mul_left _ (Int.dvd_of_emod_eq_zero
          (by rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]; simp))
    fin_cases i <;> fin_cases j <;> simp [rank2, hx, hy, hz, hs] <;> exact hmod _
  have := dvd_add h2 h1
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using this

/-- The tagged test for `C ≡ 0 (mod p)`: a precision witness (tag 0), or a direction `(1, λ)`
(tag `λ + 1 ≤ p`) or `(0, 1)` (tag `p + 1`) isotropic for `C/p ≡ [[a, b], [b, c]] (mod p)`, along
which `C` has an integral superlattice of index `p`. -/
def checkPrecT (J : Matrix (Fin 5) (Fin 5) ℤ) (p : ℕ) (a b c : ℤ)
    (e : ℕ × List ℤ × List ℤ) : Bool :=
  if e.1 = 0 then checkPrec J p a b c (e.2.1, e.2.2)
  else if e.1 ≤ p then decide ((a + 2 * b * ((e.1 : ℤ) - 1) + c * ((e.1 : ℤ) - 1) ^ 2) % p = 0)
  else decide (c % p = 0)

/-- **Binaries at an odd prime `p` dividing `det G` once**: seeds for `C ≢ 0 (mod p)`; for
`C ≡ 0 (mod p)`, precision witnesses or integral superlattices of index `p` (`checkPrecT`), and
`C = p² C'`, by induction on the determinant. -/
theorem rank2_odd_of_tables (G J P : Matrix (Fin 5) (Fin 5) ℤ) (hG : Gᵀ = G) (hJ : Jᵀ = J)
    (hP : Pᵀ * G * P = J) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hE : ∀ K : ℕ, ∃ E : Matrix (Fin 5) (Fin 5) (ZMod (p ^ K)), Eᵀ = E ∧
      J.map (Int.castRingHom (ZMod (p ^ K))) * E = (p : ZMod (p ^ K)) • 1)
    (ws : List (List ℤ × List ℤ))
    (hws : ∀ a : ℕ, a < p → ∀ b : ℕ, b < p → ∀ c : ℕ, c < p → (a == 0 && b == 0 && c == 0) = false →
      checkSeed G p a b c (ws.getD (p * p * a + p * b + c) ([], [])) = true)
    (wz : List (ℕ × List ℤ × List ℤ))
    (hwz : ∀ a : ℕ, a < p → ∀ b : ℕ, b < p → ∀ c : ℕ, c < p → (a == 0 && b == 0 && c == 0) = false →
      checkPrecT J p a b c (wz.getD (p * p * a + p * b + c) (0, [], [])) = true) :
    ∀ (n : ℕ) (C : Matrix (Fin 2) (Fin 2) ℤ), Cᵀ = C → C.det.toNat = n → 0 < C.det →
      LocallyRepresents G C p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hC hn hdet
  have hs : C 1 0 = C 0 1 := by simpa using congrFun (congrFun hC 0) 1
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℤ) < p := by omega
  -- a superlattice `C = Dᵀ C' D` with `det D = ± p` or `± p²` reduces the determinant
  have hstep : ∀ (C' D : Matrix (Fin 2) (Fin 2) ℤ), C'ᵀ = C' → Dᵀ * C' * D = C → 1 < D.det ^ 2 →
      LocallyRepresents G C p := by
    intro C' D hC' hD hDp
    have hdet' : C.det = D.det ^ 2 * C'.det := by
      rw [← hD, det_mul, det_mul, det_transpose]; ring
    have hpos : 0 < C'.det := by
      rcases lt_or_ge 0 C'.det with h | h
      · exact h
      · nlinarith
    have hlt : C'.det < C.det := by rw [hdet']; nlinarith
    exact (ih C'.det.toNat (by omega) C' hC' rfl hpos).trans (locallyRepresents_of_eq D hD p)
  by_cases h0 : (p : ℤ) ∣ C 0 0 ∧ (p : ℤ) ∣ C 0 1 ∧ (p : ℤ) ∣ C 1 1
  · by_cases h1 : (p : ℤ) ^ 2 ∣ C 0 0 ∧ (p : ℤ) ^ 2 ∣ C 0 1 ∧ (p : ℤ) ^ 2 ∣ C 1 1
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := h1
      refine hstep !![x, y; y, z] !![(p : ℤ), 0; 0, p] ?_ ?_ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> rfl
      · ext i j; fin_cases i <;> fin_cases j <;> simp
          [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, hz, hs] <;> ring
      · simp [det_fin_two]; nlinarith
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := h0
      obtain ⟨a, ha, hap⟩ := exists_natCast_eq_emod x p hp0
      obtain ⟨b, hb, hbp⟩ := exists_natCast_eq_emod y p hp0
      obtain ⟨c, hc, hcp⟩ := exists_natCast_eq_emod z p hp0
      have hnz : (a == 0 && b == 0 && c == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨k1, k2⟩, k3⟩ := hcon
        apply h1
        have d1 : (p : ℤ) ∣ x := Int.dvd_of_emod_eq_zero (by omega)
        have d2 : (p : ℤ) ∣ y := Int.dvd_of_emod_eq_zero (by omega)
        have d3 : (p : ℤ) ∣ z := Int.dvd_of_emod_eq_zero (by omega)
        rw [hx, hy, hz, sq]
        exact ⟨mul_dvd_mul_left _ d1, mul_dvd_mul_left _ d2, mul_dvd_mul_left _ d3⟩
      have hk := hwz a (by exact_mod_cast hap) b (by exact_mod_cast hbp) c
          (by exact_mod_cast hcp) hnz
      set e := wz.getD (p * p * a + p * b + c) (0, [], [])
      unfold checkPrecT at hk
      split_ifs at hk with ht0 ht1
      · rw [ha, hb, hc] at hk
        exact precision_witness G J P hJ hP p hp hp2 hE C hC x y z hx hy hz _ hk
      · -- the direction `(1, λ)`, `λ = tag - 1`: `C = D'ᵀ C' D'` with `D' = [[p, 0], [-λ, 1]]`
        simp only [decide_eq_true_eq] at hk
        rw [ha, hb, hc] at hk
        set l : ℤ := (e.1 : ℤ) - 1
        clear_value l
        have hq : (p : ℤ) ∣ x + 2 * y * l + z * l ^ 2 := by
          have := Int.dvd_of_emod_eq_zero hk
          have e1 : x + 2 * y * l + z * l ^ 2 - (x % p + 2 * (y % p) * l + z % p * l ^ 2) =
              (x - x % p) + 2 * (y - y % p) * l + (z - z % p) * l ^ 2 := by ring
          have hxm : (p : ℤ) ∣ x - x % p :=
              Int.dvd_of_emod_eq_zero
              (by rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]; simp)
          have hym : (p : ℤ) ∣ y - y % p :=
              Int.dvd_of_emod_eq_zero
              (by rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]; simp)
          have hzm : (p : ℤ) ∣ z - z % p :=
              Int.dvd_of_emod_eq_zero
              (by rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]; simp)
          have h3 : (p : ℤ) ∣ (x - x % p) + 2 * (y - y % p) * l + (z - z % p) * l ^ 2 :=
            dvd_add (dvd_add hxm (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hym _) _))
                (dvd_mul_of_dvd_left hzm _)
          have := dvd_add this h3
          rwa [show x % p + 2 * (y % p) * l + z % p * l ^ 2 +
            ((x - x % p) + 2 * (y - y % p) * l + (z - z % p) * l ^ 2) =
            x + 2 * y * l + z * l ^ 2 by ring] at this
        obtain ⟨t, ht⟩ := hq
        refine hstep !![t, y + z * l; y + z * l, C 1 1] !![(p : ℤ), 0; -l, 1] ?_ ?_ ?_
        · ext i j; fin_cases i <;> fin_cases j <;> rfl
        · ext i j; fin_cases i <;> fin_cases j <;> simp
            [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, hz, hs] <;>
            first | ring1 | linear_combination (-(p : ℤ)) * ht
        · simp [det_fin_two]; nlinarith
      · -- the direction `(0, 1)`: `C = D'ᵀ C' D'` with `D' = diag(1, p)`
        simp only [decide_eq_true_eq] at hk
        rw [hc] at hk
        obtain ⟨t, ht⟩ : (p : ℤ) ∣ z := by
          have := Int.dvd_of_emod_eq_zero hk
          rwa [Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ (dvd_refl _),
              ← Int.dvd_iff_emod_eq_zero] at this
        refine hstep !![C 0 0, y; y, t] !![1, 0; 0, (p : ℤ)] ?_ ?_ ?_
        · ext i j; fin_cases i <;> fin_cases j <;> rfl
        · ext i j; fin_cases i <;> fin_cases j <;> simp
            [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, hz, ht, hs] <;> ring
        · simp [det_fin_two]; nlinarith
  · exact rank2_seed_of_table G hG p hp hp2 ws hws C hC h0

/-! ### Odd primes not dividing the invariants: the square criterion -/

/-- **The square criterion** at an odd prime `p` dividing none of the invariants of a sublattice
`hostForm α s q r` of `G` (`square_of_hostForm` without the bound `p ≥ 5`). -/
theorem square_of_hostForm' {K : Matrix (Fin 5) (Fin 5) ℤ} {e : Matrix (Fin 5) (Fin 5) ℤ}
    {α s q r j : ℤ}
    (he : eᵀ * K * e = hostForm α s q r) (hj : α * (s * r - q ^ 2) = j) (p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hnd : ∀ n ∈ [2, α, s, s * r - q ^ 2], ¬ (p : ℤ) ∣ n) (g : Form3)
        (hg : g.HasDiagonalSquareClass j p) :
    LocallyRepresents K g.toMatrix p := by
  have := Fact.mk hp
  have h n (hn : n ∈ [2, α, s, s * r - q ^ 2]) : (n : ZMod p) ≠ 0 :=
      intCast_ne_zero_of_not_dvd (hnd n hn)
  obtain ⟨u, hu, hg⟩ := hg
  have key (x : ℤ) (hx : (p : ℤ) ∣ x - j * u ^ 2) :
      (x : ZMod p) = α * (s * r - q ^ 2) * u ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hj] at hx
    push_cast at hx
    linear_combination hx
  refine .of_host e he <| locallyRepresents_hostForm hp hp2 <| seed_hostForm_of_square
    (card_zmod_odd hp2) (by exact_mod_cast h 2 (by simp)) (h α (by simp)) (h s (by simp))
    (by exact_mod_cast h _ (by simp)) (intCast_ne_zero_of_not_dvd hu) ?_
  rcases hg with h | h | h
  exacts [Or.inl (key _ h), Or.inr (Or.inl (key _ h)), Or.inr (Or.inr (key _ h))]

/-- **Binaries at a prime `p` dividing none of the invariants of `hostForm α s q r ⊆ G`.** -/
theorem rank2_large_of_hostForm {K : Matrix (Fin 5) (Fin 5) ℤ}
    {e : Matrix (Fin 5) (Fin 5) ℤ} {α s q r : ℤ}
    (he : eᵀ * K * e = hostForm α s q r) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hnd : ∀ n ∈ [2, α, s, s * r - q ^ 2], ¬ (p : ℤ) ∣ n) (C : Matrix (Fin 2) (Fin 2) ℤ)
        (hC : Cᵀ = C) :
    LocallyRepresents K C p := by
  have hs : C 1 0 = C 0 1 := by simpa using congrFun (congrFun hC 0) 1
  let g : Form3 := ⟨C 0 0, C 0 1, C 1 1, 0, 0, α * (s * r - q ^ 2)⟩
  have hg : g.HasDiagonalSquareClass (α * (s * r - q ^ 2)) p :=
    ⟨1, fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h),
      Or.inr (Or.inr ⟨0, by simp [g]⟩)⟩
  refine (square_of_hostForm' he rfl p hp hp2 hnd g hg).trans
    (locallyRepresents_of_eq (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℤ) ?_ p)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, Form3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three, hs]

/-! ### The dual of a diagonal sublattice -/

/-- **`J E = p` for a diagonal `J`** whose entries have `p`-adic valuation at most one:
`Eᵢᵢ = p dᵢ⁻¹` for a unit `dᵢ` and `Eᵢᵢ = (dᵢ/p)⁻¹` otherwise. -/
theorem dual_diagonal (p : ℕ) (hp : p.Prime) (d : Fin 5 → ℕ)
    (hd : ∀ i, d i % p ≠ 0 ∨ (d i % p = 0 ∧ (d i / p) % p ≠ 0)) (K : ℕ) :
    ∃ E : Matrix (Fin 5) (Fin 5) (ZMod (p ^ K)), Eᵀ = E ∧
      (Matrix.diagonal fun i => (d i : ℤ)).map (Int.castRingHom (ZMod (p ^ K))) * E =
      (p : ZMod (p ^ K)) • 1 := by
  have cop : ∀ m : ℕ, m % p ≠ 0 → Nat.Coprime m (p ^ K) := fun m hm =>
    (((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun h => hm (Nat.mod_eq_zero_of_dvd h))).symm).pow_right K
  refine ⟨Matrix.diagonal fun i => if d i % p = 0 then (((d i / p : ℕ) : ZMod (p ^ K)))⁻¹
    else (p : ZMod (p ^ K)) * ((d i : ℕ) : ZMod (p ^ K))⁻¹, Matrix.diagonal_transpose _, ?_⟩
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [eq_intCast, Int.cast_natCast, Pi.smul_apply, smul_eq_mul, mul_one]
  split_ifs with h
  · have hd' : (d i / p) % p ≠ 0 := by
      rcases hd i with h' | h'
      · exact absurd h h'
      · exact h'.2
    have e : ((d i : ℕ) : ZMod (p ^ K)) = (p : ZMod (p ^ K)) * ((d i / p : ℕ) : ZMod (p ^ K)) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
    rw [e, mul_assoc, ZMod.coe_mul_inv_eq_one _ (cop _ hd'), mul_one]
  · rw [mul_left_comm, ZMod.coe_mul_inv_eq_one _ (cop _ h), mul_one]

/-- A prime dividing a product of primes is one of them. -/
theorem mem_of_dvd_prod_primes (p : ℕ) (hp : p.Prime) : ∀ qs : List ℕ,
  (∀ q ∈ qs, q.Prime) → p ∣ qs.prod → p ∈ qs
  | [], _, h => absurd (Nat.le_of_dvd one_pos h) (by have := hp.two_le; omega)
  | q :: qs, hq, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hq q List.mem_cons_self)).mp h1))
    · exact List.mem_cons_of_mem _ (mem_of_dvd_prod_primes p hp qs
        (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) h1)

/-! ### From binaries to every rank at most 2 -/

/-- **Local 2-universality from the binaries.** A lattice representing every positive binary over
`ℤ_p` represents every lattice of rank at most 2 over `ℤ_p`. -/
theorem locallyRepresents_rank_le_2 {ι : Type*} [Fintype ι] {K : Matrix ι ι ℤ} {p : ℕ}
    (h : ∀ C : Matrix (Fin 2) (Fin 2) ℤ, Cᵀ = C → 0 < C.det → LocallyRepresents K C p) :
    ∀ ⦃m : ℕ⦄, m ≤ 2 → ∀ T : GramLattice (Fin m), LocallyRepresents K T.gram p := by
  intro m hm T
  match m, hm, T with
  | 0, _, T => exact fun _ => ⟨0, fun i => i.elim0⟩
  | 1, _, T =>
    have ht : 0 < T.gram 0 0 := by simpa [Matrix.det_unique] using T.gram_det_pos
    refine (h (rank2 (T.gram 0 0) 0 1) (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      (by simp [rank2, det_fin_two, ht])).trans
      (locallyRepresents_of_eq (!![1; 0] : Matrix (Fin 2) (Fin 1) ℤ) ?_ p)
    ext i j; fin_cases i; fin_cases j; simp [rank2, Matrix.mul_apply, Fin.sum_univ_two]
  | 2, _, T => exact h T.gram T.gram_isSymm.eq T.gram_det_pos

end KimKimOh.LocalGeneric
