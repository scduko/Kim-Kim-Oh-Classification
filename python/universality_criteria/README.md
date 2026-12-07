# Minimal criteria for 3-universality

This supplement reproduces the finite calculation in Appendix A of Scott Duke Kominers’s [*Minimal Criteria for* # Minimal criteria for 3-universality

This supplement reproduces the finite calculation in Appendix A of Scott Duke Kominers’s 3`$*-Universality*](https://hexagonmath.org/2612.00625v1). For each of the four families in Lemma 3.2, it determines which ternary lattices occur in no member of the family. Theorem 1.1 uses these common exceptions to give the 48 minimal criterion sets. The checker writes all 48 from the six rows of Table 1.

The checker is [`verify_ternary_criteria.py`](verify_ternary_criteria.py). The preprint includes
the same file in its `anc/` directory.

Run these commands from the directory containing this README with Python 3.9 or later. The checker uses exact integer arithmetic and the standard library. It prints its report to standard output, and the files in `expected_output/` give the reference transcript and the reference CSV.

| Task | Command | Expected output |
| --- | --- | --- |
| Check the four families | `python3 verify_ternary_criteria.py` | [`expected_output/criteria_verification.txt`](expected_output/criteria_verification.txt): the four rows of Table 2, followed by the count of 48 six-member sets |
| Regenerate the list | `python3 verify_ternary_criteria.py --csv check.csv` | The same transcript, and a CSV identical to [`expected_output/Ternary_criteria_48.csv`](expected_output/Ternary_criteria_48.csv) |

To compare both outputs byte for byte:

```sh
python3 verify_ternary_criteria.py --csv check.csv > check.txt
cmp expected_output/criteria_verification.txt check.txt
cmp expected_output/Ternary_criteria_48.csv check.csv
```

## Guide to the appendix

| Preprint | Computation | In [verify_ternary_criteria.py](verify_ternary_criteria.py) |
| --- | --- | --- |
| Appendix A.1 | Enumerate the remaining patterns $(a,b,u,v,w)$ after reduction to $1\le a<t$ and $a\le b\le4$ | `patterns` |
| Appendix A.2 | Find one triple of vectors in $W$ for each pattern that works for every $c\ge8$ | `projection_data`, `covers_tail` |
| Appendix A.3 | For each positive-definite input with $b\le c<8$, decide whether its residual binary Gram matrix occurs in a lattice of minimum at least $t$ | `allowed_residual`, `verify_family` |
| Appendix A.4 | Exhaust the host vectors, identify exceptions up to integral isometry and check the four stated minima | `host_shells`, `target_shell`, `isometric`, `verify_table_one` |

The cases $a\ge t$ and $a<t$, $b\ge5$ are handled by the constructions in Appendix A.1. The necessity and sufficiency arguments for the full criterion are in Sections 3 and 4. Appendix B describes the [Lean formalization](../../lean/docs/UNIVERSALITY_CRITERIA.md). Its [certificate generator](../../lean/scripts/universality_criteria/gen_criteria.py) records explicit witnesses in Lean for the same four families.

## Gram matrices and the search

A CSV field `a b c u v w` represents the matrix $\Gamma(a,b,c;u,v,w)$ with rows $(a,u,v)$, $(u,b,w)$, and $(v,w,c)$. For example, `1 2 2 0 0 1` denotes $\langle1\rangle\perp A_2$. In the [classification supplement](../README.md#matrices-and-congruences), the same matrix would be stored as `1 0 2 0 1 2`.

Fix a family $W\perp K$ with $\min K\ge t$. Since $a<t$, the first basis vector must map to a vector $x$ in $W$. Write $y,z$ for the projections of the other two images to $W$. For fixed $a,b,u,v$, the search retains the triples of integers $d=b-Q(y)$, $n=Q(z)$, and $p=(y,z)$. The two components in $K$ must then have Gram matrix $[d,e,c-n]$, where $e=w-p$. Varying $c$ and $w$ reuses these triples.

For $c\ge8$, one triple suffices if $d=e=0$ and $8-n\ge t$, or if $d\ge t$ and $d(8-n-t)\ge e^2$. For $b\le c<8$, the checker tests the residual exactly. The zero matrix always occurs. In rank one the least positive value is the gcd of its entries. In rank two, completing the square gives the finite minimum test of Appendix A.3.

## Counts and criterion sets

The last two columns of Table 2 count the exceptional input matrices and the isometry classes they represent. A class may have several matrices in the reduced search.

| $W$ | $t$ | Patterns | Matrices with $c<8$ | Exceptional matrices | Classes |
| --- | ---: | ---: | ---: | ---: | ---: |
| $I_4\perp[2,1,4]$ | 4 | 63 | 296 | 1 | 1 |
| $I_3\perp P_4$ | 4 | 63 | 296 | 8 | 4 |
| $I_4$ | 3 | 40 | 195 | 8 | 3 |
| $I_5$ | 4 | 63 | 296 | 4 | 4 |

Here $P_4=\Gamma(2,2,4;1,0,1)$. Each CSV row begins with its index and the three compulsory lattices $I_3$, $\langle1\rangle\perp A_2$, and $\langle1,3,3\rangle$. The last three fields give one choice from each of the sets $\mathcal A$, $\mathcal B$, and $\mathcal C$ of Table 1, in that order. The $4\cdot3\cdot4=48$ choices are listed with $\mathcal C$ varying fastest.
