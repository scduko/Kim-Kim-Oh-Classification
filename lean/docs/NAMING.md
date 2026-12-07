# Naming conventions

The names in this library follow ten rules. They aim at names that generalize across ranks and
that place each result in its context.

1. **Parametric where the papers are.** A notion the papers define for every `n` takes `n` as an
   argument: `IsometryClass n`, `IsometryClass.of`, `RepresentsClass`, `isometrySetoid n`,
   `UniversalityCriteria.IsCriterionSet n`, `UniversalityCriteria.exceptionalSet n L`,
   `UniversalityCriteria.IsExceptionalSet n E`, `UniversalityCriteria.IsCompulsory n`. The
   classification and the criteria share one notion of isometry class.

2. **One `n`, one numeral.** An object tied to one `n` says so. A definition takes the numeral
   as a suffix (`Classification.list3`, `UniversalityCriteria.testLattices2`,
   `UniversalityCriteria.testRow3`, `ofGram3`, `Form3`); a theorem name takes it as its own
   component (`Classification.classification_3`, `Classification.candidates_6`,
   `UniversalityCriteria.isUniversal_3_iff_lift`). The numeral is the `n` of `n`-universality;
   for a construction of lattices of one rank it is that rank. For the criteria the two agree.

3. **Numerals, not words.** Every such index is a numeral, and the rank words become numerals
   too: `binary` and `ternary` become `rank2` and `rank3` (`rank2_normalForm`), `Tern` is
   `Form3`, and `binLat`, `ternLat` are `ofGram2`, `ofGram3`.

4. **Values keep Mathlib's spelling.** A number that is a value in the statement rather than an
   index keeps the word form Mathlib uses (`two_mul`, `Nat.prime_two`). This covers the prime 2
   (`TwoAdic`, `pMassTwo`, `isTwoSymbolOf`), constants (`rootE8_two`: the diagonal entries are
   2) and bounds (`MinTwo6`: minimum at least 2). An identifier cannot begin with a digit.

5. **Abbreviations are spelled out**: `represents`, `isometric`, `anisotropic`, `isotropic`,
   `orthogonalSum`, `standard`, `diagonal`, `quadraticForm`, `bilinearForm`, `classNumberOne`,
   `normalForm`, `weight`, `check`, `block`, `witness`, `correction`, `exclusion`,
   `sufficiency`, `certificate`, `profile`, `table`, and so on. Mathlib's own tokens stay
   (`det`, `gram`, `mod`, `dvd`, `mulVec`, `dotProduct`, `posDef`, `card`, `ncard`, `aut`,
   `zmod`, `padic`, `sq`, `iff`, `symm`), as do single letters and Greek names that follow the
   papers' notation (`P_A`, `ℓ`, `σ`).

6. **Concrete lattices carry the papers' notation.** `Iₙ` is `standardLattice n`. A root
   lattice is `root` and its symbol, whose subscript is the rank (`rootA2`, `rootE8`). The
   diagonal lattice `⟨a, b, …⟩` is `diagonal` and its entries (`diagonal3` is `⟨3⟩`,
   `diagonal33` is `⟨3, 3⟩`); Kim–Kim–Oh's `[a, b, c]` and `[a, b, c, d, e]` are `bracket` and
   their entries (`bracket213`, `bracket21212`). In these two families the digits are entries,
   never a rank. Paper labels stay as printed (`L6`, `L9`, `K3`, `Lambda117`), and orthogonal
   sums concatenate their parts (`I6A2`, `E7I6`). General constructions carry the word
   `Lattice` (`diagonalLattice d`, `bracketLattice2 a b c`, `bracketLattice3 a b c d e`,
   `rootLatticeA n`), and each named lattice is proved equal to its general construction
   (`bracketLattice2_eq_bracket213`, `rootLatticeA_eq_rootA2`). A name ending in `Fin` is the
   version indexed by `Fin n`, as used in the statements (`orthogonalSumFin`,
   `diagonalLatticeFin`).

7. **No names that differ only in case.** A proposition and its proof differ by a `Statement`
   suffix: `Classification.StarredCasesStatement` and `Classification.starredCases`,
   `UniversalityCriteria.MinimalCriteria3Statement` and `UniversalityCriteria.minimalCriteria3`,
   `Classification.ClassificationLe8Statement` and `Classification.classification_le_8`.

8. **The development describes; the root index cites.** `KimKimOh/Results.lean` restates each
   headline theorem under its paper number (`Completion.theorem_1_2`,
   `MinimalCriteria.theorem_1_1`, `Kominers2008.theorem_2`). Existing index names are retained if a result is
   renumbered in the paper. Everything else has a descriptive name.

9. **Namespaces and modules follow the same rules**: `ClassNumberOne2`, `Form3`, `Lambda117`,
   `OddNormalForm`, `Classification.Sufficiency6`, `Classification/Candidates2`.

10. **Generated chunk labels stay.** Labels such as `t_0_5`, `en3_2_0`, `dispatch3_1_4` and
    `pc32_0` index generated data and are referenced only by the generated aggregators.

The first release (`v4`) named Theorem 1.2 `KimKimOh.MainTheorem` and its proof
`KimKimOh.mainTheorem`; these names remain as deprecated aliases.
