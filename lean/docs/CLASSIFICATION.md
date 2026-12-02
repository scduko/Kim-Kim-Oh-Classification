# The classification for 2 ≤ n ≤ 8

This guide maps the classification of minimal-rank `n`-universal lattices for `2 ≤ n ≤ 8` to the
Lean proof. The classification is due to Kim, Kim and Oh (1999) for `n ≤ 5` and to Oh (2000) for
`6 ≤ n ≤ 8`. Kim, Kim and Oh left three cases open, which Theorem 1.2 of the manuscript settles
(`docs/PAPER_CORRESPONDENCE.md`). Paths are relative to `lean/`.

## The statement

For an integer `n ≥ 1`, `u_ℤ(n)` is the least rank of an `n`-universal positive-definite integral
lattice. `Classification.ClassificationStatement n u list`
(`KimKimOh/Classification/Statement.lean`) says that no lattice of rank less than `u` is
`n`-universal, and that a lattice of rank `u` is `n`-universal exactly when it is isometric to one
on `list`. A lattice of rank `r` is a `GramLattice (Fin r)`; every lattice is isometric to one of
these (`isometric_reindex`).

The statements, the lists and the theorems of the classification are in the namespace
`KimKimOh.Classification`, written `Classification.…` below (for example
`KimKimOh.Classification.classification_le_8`); the lattice constructions and the general facts
about lattices and representations that the proof uses are in `KimKimOh` (for example
`isometric_reindex`, `complement_universal`, `exists_units_split`). The names of the first release,
`KimKimOh.mainTheorem` and `KimKimOh.MainTheorem`, remain as deprecated aliases of
`Classification.starredCases` and `Classification.StarredCasesStatement`.

| `n` | `u_ℤ(n)` | the list (Lean name) |
| --- | --- | --- |
| 2 | 5 | `I₅`, `⟨1,1,1,1,2⟩`, `⟨1,1,1,1,3⟩`, `⟨1,1,1,2,2⟩`, `⟨1,1,1,2,3⟩`, `I₃⊥A₂`, `I₃⊥[2,1,3]`, `⟨1,1,2⟩⊥A₂`, `⟨1,1,3⟩⊥A₂`, `I₂⊥[2,1,2,1,2]`, `I₂⊥[2,1,2,1,3]` (`Classification.list2`) |
| 3 | 6 | `⟨1⟩ ⊥ N` for the eleven `N` above (`Classification.list3`) |
| 4 | 7 | `I₇`, `I₆⊥A₁`, `I₅⊥A₂` (`Classification.list4`) |
| 5 | 8 | `I₈`, `I₇⊥A₁` (`Classification.list5`) |
| 6 | 13 | `E₆⊥I₇`, `E₇⊥I₆` (`Classification.list6`) |
| 7 | 15 | `E₈⊥I₇`, `E₇⊥I₈`, `E₇6[1½]⊥I₇` (`Classification.list7`) |
| 8 | 16 | `E₈⊥I₈` (`Classification.list8`) |

The theorem is

```lean
-- namespace KimKimOh.Classification
theorem classification_le_8 : ClassificationLe8Statement
```

in `KimKimOh/Classification/Main.lean`, where `ClassificationLe8Statement` is the conjunction of
`ClassificationStatement 2 5 list2`, …, `ClassificationStatement 8 16 list8`
(`KimKimOh/Classification/Statement.lean`). It has no hypotheses. Its axioms are `propext`,
`Classical.choice` and `Quot.sound` (`scripts/CheckAxiomsClassificationMain.lean`); the part for
`n ≤ 5`, `Classification.classification_le_5` (`KimKimOh/Classification/Sufficiency.lean`), is
audited by `scripts/CheckAxiomsClassification.lean`.

Each half of `Classification.ClassificationStatement` has its own proof. The candidate theorems show
that every `n`-universal lattice of minimal rank is on the list. The universality theorems show that
every lattice on the list is `n`-universal. `Classification.classificationStatement_of` combines
them, in `Classification.classification_2`, …, `Classification.classification_8`.

**The number of classes.** No two entries of a list are isometric (`Classification.list2_pairwise`,
…, `Classification.list5_pairwise`, `Classification/Distinct.lean`; `Classification.list6_pairwise`,
`Classification.list7_pairwise`, `Classification/Main.lean`). The determinants separate all
but three pairs of entries of `Classification.list2`, and in each of those one lattice has more
orthogonal unit vectors: `⟨1,1,1,1,3⟩` and `I₃ ⊥ A₂`, `⟨1,1,1,2,2⟩` and `I₂ ⊥ [2,1,2,1,2]`,
`⟨1,1,1,2,3⟩` and `⟨1,1,2⟩ ⊥ A₂` (`not_isometric_of_units`). The entries of `Classification.list3`
follow by cancelling a unit (`isometric_of_lift`), and those of `Classification.list4`, …,
`Classification.list7` have distinct determinants (`E₆`, `E₇`, `E₈` and `E₇6[1½]` have determinants
3, 2, 1 and 3). So there are exactly 11, 11, 3, 2, 2, 3 and 1 classes:

```lean
-- namespace KimKimOh.Classification
theorem classification_count :
    (universalClasses 2 5).ncard = 11 ∧ (universalClasses 3 6).ncard = 11 ∧
      (universalClasses 4 7).ncard = 3 ∧ (universalClasses 5 8).ncard = 2 ∧
      (universalClasses 6 13).ncard = 2 ∧ (universalClasses 7 15).ncard = 3 ∧
      (universalClasses 8 16).ncard = 1
```

where `universalClasses n u` is the set of `IsometryClass u` of `n`-universal lattices of rank `u`
(`Classification.ncard_universalClasses`).

## The candidates

| Kim–Kim–Oh | Lean |
| --- | --- |
| §3: a 2-universal lattice has rank at least 5, and in rank 5 is on the list | `Classification.candidates_2` (`Classification/Candidates2.lean`), with the escalation steps of `Classification/Candidates2/Lemmas.lean`, `Classification/Candidates2/StepA2.lean`, `Classification/Candidates2/Step23.lean`, `Classification/Candidates2/Step33.lean` |
| Proposition 3: an `n`-universal lattice is `I_{n-2} ⊥ N` with `N` 2-universal | `complement_universal` (`Classification/Reduce.lean`) |
| Proposition 3, `n = 3` | `Classification.candidates_3` (`Classification/Reduce.lean`) |
| Proposition 3, `n = 4`: eight of the eleven `I₂ ⊥ N` are not 4-universal | `Classification.candidates_4` (`Classification/Candidates4.lean`), with the eight non-representation facts of `Classification/Candidates4/Exclusions.lean` |
| Proposition 3, `n = 5` | `Classification.candidates_5` (`Classification/Candidates4.lean`); `I₆ ⊥ A₂` is excluded by Theorem 1.2(iii) (`not_isUniversal_I6A2`) |
| Oh, §2: a 6-universal lattice has rank at least 13, and in rank 13 is `E₆⊥I₇` or `E₇⊥I₆` | `Classification.candidates_6` (`Classification/Candidates6.lean`), with the even parts of `Classification/Exceptional.lean` and `Classification/Unique.lean` |
| Oh, Corollary 3.2 and Theorem 3.3, `n = 7` | `Classification.candidates_7` (`Classification/Candidates7.lean`): `I₇ ⊥ A₆77[2 1/7]`, `E₇ ⊥ D₇` and `E₇ ⊥ A₆77[2 1/7]` are excluded |
| Oh, Theorem 3.1, `n = 8` | `Classification.candidates_8` (`Classification/Candidates8.lean`) |

The escalation of §3 splits off unit vectors (`exists_units_split`, `Classification/Units.lean`)
and decides the small cases by reduction of binary and ternary forms. The eight exclusions are
kernel searches (`not_represents_of_searchL`, `Classification/Search.lean`). Each search bounds the
coordinates of short vectors by a Cauchy–Schwarz certificate and runs a depth-first search over
the images of a basis, up to the symmetries of the host. `scripts/classification/gen_exclusions.py`
runs the same searches first and writes the module.

## Universality of the listed lattices

| Lattices | How they are proved universal | Lean |
| --- | --- | --- |
| The nine lattices of `Classification.list2` of class number 1 | Class number 1 and local 2-universality | `cno2_isUniversal` (`Genus/ClassNumberOne2.lean`, `Genus/ClassNumberOne2/*.lean`) |
| `⟨1,1,2⟩⊥A₂`, `⟨1,1,3⟩⊥A₂` | Kim–Kim–Oh, Theorem 1, proved for Theorem 1.2 | `kko112_universal`, `kko113_universal` (`Genus/Kko112.lean`, `Genus/Kko113.lean`) |
| Eight lattices `⟨1⟩ ⊥ N` of `Classification.list3` | Class number 1 and local 3-universality | `cno3_isUniversal` (`Genus/ClassNumberOne3.lean`, `Genus/ClassNumberOne3/*.lean`) |
| `⟨1⟩ ⊥ ⟨1,1,1,2,3⟩ = I₄ ⊥ A₁ ⊥ ⟨3⟩` | The complement of `A₁ ⊥ A₂` in `I₉` | `Classification.isUniversal_I4A13`, from `represents_compl_A1A2` (`Classification/KimOh.lean`) |
| The two starred lattices `⟨1⟩ ⊥ ⟨1,1,2⟩ ⊥ A₂ ≅ L₆` and `⟨1⟩ ⊥ ⟨1,1,3⟩ ⊥ A₂ ≅ L₉` | Theorem 1.2 | `Classification.starredCases`, with `Classification.id3_L6`, `Classification.id3_L9` |
| `I₇`, `I₆⊥A₁`, `I₅⊥A₂` | Class number 1 and local 4-universality | `Genus/ClassNumberOneN/*.lean`, `Genus/List4/*.lean` |
| `I₈` | Class number 1 and local 5-universality | `Genus/ClassNumberOneN/I8.lean`, `Genus/List5/I8.lean` |
| `I₇⊥A₁` | The complement of `A₁` in `I₉` | `Classification.isUniversal_I7A1`, from `represents_compl_A1` |

For `6 ≤ n ≤ 8` (Oh 2000):

| Lattices | How they are proved universal | Lean |
| --- | --- | --- |
| `E₇⊥I₆` (Oh, Theorem 2.3) | The genus of `I₈⊥A₁` is `{I₈⊥A₁, E₇⊥I₂}` and `I₈⊥A₁` is locally 6-universal; Oh's Lemma 2.2 (a set of coordinates of even sum, from the code of the annihilator modulo 2); for the `D₇` case, class number 1 of `E₇⊥A₁` | `Classification.Sufficiency6.isUniversal_E7I6` (`Classification/Sufficiency6/E7I6.lean`, `Classification/EvenCoords.lean`, `Genus/I8A1/`, `Genus/E7A1/`) |
| `E₆⊥I₇` (Oh, Theorem 2.5) | Senary sums of squares lie in `D_t ⊥ I_{10−t} ⊆ E₆ ⊥ I₇`; otherwise `ℓ ⊆ E₇ ⊥ I₂`, reduced through `E₇` modulo 3 and the genus `{⟨3⟩⊥I₇, E₆⊥I₂}` (replacing Oh's appeal to Kim–Oh's Theorem 4.4(2)) | `Classification.Sufficiency6.isUniversal_E6I7` (`Classification/Sufficiency6/*.lean`, `Genus/E6I2/`) |
| `E₈⊥I₈` (Oh, Theorem 3.1) | `ℓ` is represented by `I₁₁` over every `ℤ_p`, hence by `I₁₁` or `E₈⊥I₃`; a sublattice of `I₁₁` lies in `D_s ⊥ I_{11−s}`, or in `I₂ ⊥ D₉` and then in a lattice that `E₈⊥I₆` or `E₈⊥A₂` represents; this supplies the justification missing from Oh's treatment of `⟨9⟩⊥I₈` (*Oh's Theorem 3.1 and the case `⟨9⟩ ⊥ I₈`* below) | `Classification.Sufficiency8.isUniversal_E8I8` (`Classification/Sufficiency8/*.lean`, `Genus/E8A2/`, `Genus/TwoAdicI/I11*.lean`) |
| `E₈⊥I₇` (Oh, Corollary 3.2) | `E₈⊥I₈` represents `⟨1⟩ ⊥ ℓ`, and the unit vector lies in `I₈` | `Classification.Sufficiency8.isUniversal_E8I7` |
| `E₇⊥I₈` (Oh, Theorem 3.3) | `ℓ` is represented by `I₁₀` or `E₈⊥I₂`; Lemma 2.2 for `I₁₀`, and the 120 classes of `E₈/2E₈` for `E₈⊥I₂` | `Classification.Sufficiency7.isUniversal_E7I8` (`Classification/Sufficiency7/E7I8.lean`, `Genus/TwoAdicI/I10*.lean`) |
| `E₇6[1½]⊥I₇` (Oh, Theorem 3.3) | `ℓ` is represented by `A₂⊥I₈` or `E₇6[1½]⊥I₂`; the sublattices of `A₂⊥I₈` by explicit embeddings, and Oh's hard case `A₇72[3 1/8]` through the genus of `A₂⊥I₇` | `Classification.Sufficiency7.isUniversal_E7gI7` (`Classification/Sufficiency7/*.lean`, `Genus/A2I7/`, `Genus/A2I8/`, `Genus/TwoAdicI/A2I8*.lean`) |

Over `ℤ₂`, `I₁₀` represents every form of rank 7 and `I₁₁` every form of rank 8 (the local
`n`-universality of `I_{n+3}` for `n = 7, 8`), `I₈⊥A₁` every form of rank 6 and `A₂⊥I₈` every form
of rank 7. These are proved from the block sums of 2-adic pieces (`Genus/Pieces.lean`): every form
is a block sum, up to order, and each sorted block sum has a witness checked by the kernel
(`Genus/TwoAdicI/`). At the odd primes, `I_{n+3} = ⟨1⟩ ⊥ I_{n+2}` reduces to `I₉`
(`Genus/TwoAdicI/Local.lean`). The genera of `I₁₀` and `I₁₁` are those of Kneser's classification
of the unimodular lattices of rank at most 13 in QuadFormsKB.

**Class number 1.** For a lattice `L` whose genus has one class, every lattice that `L` represents
over every `ℤ_p` is represented by `L` (`LocalGlobal`, `Classification/Inputs.lean`). This is the
genus representation theorem of the vendored QuadFormsKB. The class number is 1 when the mass
equals `1/|Aut L|`. The Conway–Sloane mass formula of QuadFormsKB gives the mass from the local
symbols. `|Aut L|` comes from `L ≅ A ⊥ I_r` with `A` without vectors of norm 1:
`|Aut L| = 2^r r! |Aut A|` (`card_aut_sumI`). The nine cores `A` and their automorphism counts are
proved once in `Genus/Cores.lean`, by a certified enumeration. The senary masses use
`ζ_D(3)` for the determinants that occur (`Genus/Zeta3.lean`).

**Local universality.** `L` represents every lattice of rank at most `n` over every `ℤ_p`
(`LocallyUniversal`):

* at `p = 2`, through the 2-adic normal forms. Every form of rank `k` and nonzero determinant is
  represented over `ℤ₂` by one of finitely many normal forms (`Genus/TwoAdic.lean` for ranks 2
  and 3, `Genus/TwoAdicN.lean` and `Genus/TwoAdic{4,5,6}*.lean` for ranks 4 to 6, by
  `covers_step`). `L` represents each normal form exactly, with a witness matrix checked by the
  kernel;
* at an odd prime dividing the determinant, through seeds modulo `p` and Hensel's lemma
  (`Genus/LocalGeneric.lean`, `Genus/LocalRank3.lean`, `Genus/OddNormalForm.lean`,
  `Local/PrecisionP.lean`);
* at the other odd primes, through a sublattice of a fixed shape (`hostForm`). Higher ranks split
  off `⟨1⟩` (`Genus/SplitOne.lean`), and `locallyRepresents_rank_le_2` and
  `locallyRepresents_rank_le_3` reduce the small ranks to binaries and ternaries.

**Kim–Oh's theorem.** `I₉` represents every senary lattice of even determinant (Kim–Oh 1997,
Proposition 3.1; `KimOh9.kimOh9`, `Genus/KimOh9.lean`). The genus of `I₉` has two classes, `I₉`
and `E₈ ⊥ I₁` (QuadFormsKB). A lattice represented by `E₈ ⊥ I₁` with even determinant is also
represented by `I₉`, through the 135 sublattices of type `D₈` of `E₈` (`Genus/KimOh9D8.lean`,
`Genus/KimOh9Data.lean`). Local representations by `I₉` are checked at every prime
(`Genus/KimOh9Local*.lean`).

## Generated modules and kernel checks

The class number 1 and local universality modules are generated. Each generated module says which
script wrote it (`scripts/README.md`, section *The classification*). Their finite facts are
propositions proved by `decide +kernel`:

* the automorphism enumerations of the cores (`Genus/Cores.lean`);
* the local witness tables (`Genus/ClassNumberOne2/*.lean`, `Genus/ClassNumberOne3/*.lean`,
  `Genus/List4/*.lean`, `Genus/List5/I8.lean`, `Genus/KimOh9Local*.lean`);
* the covering tables of the 2-adic normal forms of ranks 4 to 6 (`Genus/TwoAdic{4,5,6}*.lean`),
  checked in chunks to bound the memory of the kernel;
* the eight exclusion searches (`Classification/Candidates4/Exclusions.lean`).

## Departures from Kim–Kim–Oh

* **The classical inputs are proved.** Kim, Kim and Oh use that a lattice of class number 1
  represents every lattice it represents locally, and compute class numbers from tables. Here the
  genus representation theorem and the mass formula are those of QuadFormsKB, and every class
  number and automorphism count is checked.
* **Local universality by normal forms.** Where Kim, Kim and Oh cite the local theory (O'Meara),
  the formalization covers each `ℤ_p` by normal forms or seeds with witnesses checked by the
  kernel.
* **The starred cases.** Kim, Kim and Oh leave `I₃ ⊥ A₁ ⊥ A₂`, `I₃ ⊥ A₂ ⊥ ⟨3⟩` (rank 6, `n = 3`)
  and `I₆ ⊥ A₂` (rank 8, `n = 5`) open. Theorem 1.2 decides them, so the classification has no
  remaining hypothesis.

## Oh's Theorem 3.1 and the case `⟨9⟩ ⊥ I₈`

Oh's Theorem 3.1 says that `E₈⊥I₈` is 8-universal. The theorem is true:
`Classification.Sufficiency8.isUniversal_E8I8` proves it without hypotheses. One step of the
published proof, however, needs a justification that the paper does not give. The formalization
does not follow that step; it proves the case by a different argument, described here.

**The published argument.** Let `ℓ` be a lattice of rank 8. `I₁₁` represents `ℓ` over every
`ℤ_p`, and the genus of `I₁₁` is `{I₁₁, E₈⊥I₃}`, so `ℓ` is represented by `I₁₁` or by `E₈⊥I₃`; the
second case is immediate. For `ℓ ⊆ I₁₁`, Oh's Lemma 2.2 (the annihilator of `ℓ` modulo 2) either
places `ℓ` in a lattice that `E₈⊥I₈` represents or reduces it to its projection `ℓ'` to a
summand `D₉`. At that point `ℓ'` has rank 8, its determinant is `≡ 1 (mod 8)`, and it lies in a
sublattice of `I₉` of rank 9 and determinant 9. Oh treats these sublattices of `I₉` in turn. For
the one isometric to `⟨9⟩⊥I₈` the proof says that `ℓ'` is represented by
`Λ = ⟨e₁−e₂, …, e₇−e₈, e₈−3e₉, e₈+3e₉⟩` (determinant 36) "and hence by `A₈⊥I₅`".

**What is missing.** `A₈⊥I₅` does not represent `Λ` itself. `Λ` contains `D₈ =
⟨e₁−e₂, …, e₇−e₈, e₇+e₈⟩` (`e₇+e₈ = (e₇−e₈) + (e₈−3e₉) + (e₈+3e₉)`). An embedding of `D₈` would
send its connected root system into one component of the root system `A₈ + D₅` of `A₈⊥I₅`; `D₅`
has rank 5, and `A₈` has no sublattice of type `D₈` of full rank (determinants 9 and 4 give no
integral index). So the step needs the narrower statement for the lattice at hand: every
sublattice of `Λ` of rank 8 with determinant `≡ 1 (mod 8)` is represented by `A₈⊥I₅`, or by
`E₈⊥I₆`. This statement is not proved in the paper, and it is not refuted by `D₈`, whose
determinant 4 is not `≡ 1 (mod 8)`. The formalization neither proves nor uses it.

**The argument formalized.** Let `ℓ ⊆ I₁₁` of rank 8, with basis matrix `X : ℤ^{11×8}`
(`Classification/Sufficiency8/`):

1. The annihilator of the columns of `X` modulo 2 has at least 8 elements and contains a word of
   weight `s` with `3 ≤ s ≤ 9`; the weights of the combinations of three independent words are
   determined by how the coordinates distribute over 7 patterns, and a finite check excludes the
   other weights (`exists_weight_three_nine`, `Code.lean`). Like Oh's Lemma 2.2, this uses the
   annihilator modulo 2; the bound on the weight is a finite check here.
2. If `s ≤ 8`, then `ℓ ⊆ D_s ⊥ I_{11−s}`, and `D_s ⊆ D₈ ⊆ E₈` gives a representation by
   `E₈⊥I₈` (`represents_of_weight_le8`, `Embed.lean`).
3. If `s = 9`, then `ℓ ⊆ I₂ ⊥ D₉`. Let `M ⊆ D₉` be the projection of `ℓ`, spanned by the
   columns of the projected column matrix `XC : ℤ^{9×8}` (the rows of `X` on the support of the
   word). The projection can lower the rank, so `XCᵀ XC` can be singular. Let `u` be a primitive
   vector of `ℤ⁹` orthogonal to the columns of `XC` (`Nine.lean`):
   * if `XCᵀ XC` is singular, `u` can be taken with `u₀ = 0` (`exists_kernel_zero`), and the next
     case applies;
   * if `u` has an even and an odd entry, `M ⊆ D_t ⊥ D_{9−t}`, represented by `E₈⊥I₈`
     (`rep_of_even_entry`);
   * if `u` is odd with `w ≥ 2` entries prime to 3, then after a signed permutation `M` lies in
     `N_w = {x ∈ D₉ : x₁ + ⋯ + x_w ≡ 0 (mod 3)}`, which `E₈⊥I₆` represents by explicit matrices
     `Z2`, …, `Z9` (`rep_N`, `rep_N_of_kernel`; generated by
     `scripts/classification/oh8/gen_nw.py`). For `w = 1` there is no such embedding, which is
     why the last case is treated separately. In `N₁ = {x ∈ D₉ : x₁ ≡ 0 (mod 3)}` (determinant
     36) the last eight coordinates contain a copy of `D₈`. An embedding into `E₈⊥I₆` would put its
     connected root system in the `E₈` component, since the other root component, `D₆`, has rank
     6, so the real span of this `D₈` would fill the `E₈` factor. But `3e₁ + e₂ ∈ N₁` projects to
     that span with norm 1, and `E₈` has no vector of norm 1;
   * if `u` is odd with exactly one entry prime to 3 (`HardRep`, reached only when `XCᵀ XC` is
     nonsingular), `E₈⊥A₂` represents `XCᵀ XC` over every `ℤ_p`: `XCᵀ XC = XCᵀ T XC` for `T = I₉`
     and for `T = I₉ + uuᵀ`, and `E₈⊥A₂` represents `I₉` over `ℤ_p` for `p ≥ 5` and `I₉ + uuᵀ` over
     `ℤ₃` and `ℤ₂`, by seeds and Hensel's lemma. `E₈⊥A₂` has class number 1 (its mass is
     `1/8360755200 = 1/(|W(E₈)| · 12)`, `Genus/E8A2/`), so it represents `XCᵀ XC`, and
     `E₈⊥A₂ ⊆ E₈⊥I₃`. `HardRep` is proved (`hardRepresents`, `Hard.lean`), not assumed: the final
     theorem `represents_I11` applies it.


   In the last two cases `E₈⊥I₆` represents `XCᵀ XC`, and the remaining `I₂` of `E₈⊥I₈` takes
   the two coordinates of `I₂`. The four cases cover every `M`, those of Oh's case `⟨9⟩⊥I₈` among
   them.

The genus of `I₁₁` and the local 8-universality of `I₁₁` follow the published proof; the kernel
vector `u`, the lattices `N_w`, the degenerate case and the class number 1 of `E₈⊥A₂` are supplied
by this development and replace Oh's case analysis of the sublattices of `I₉` of determinant 9.
The assembly is `Classification.Sufficiency8.isUniversal_E8I8` (`Classification/Sufficiency8.lean`).
