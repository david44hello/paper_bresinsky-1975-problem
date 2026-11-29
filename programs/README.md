# Ancillary Verification Files — Bresinsky's (1975) Problem (Expanded Version)

Author: Dave Goel

This directory collects the exact symbolic and arithmetic verification scripts accompanying Sections 7.4, 8.2, and 8.3 of *Bresinsky's problem (1975) has a negative answer, and other miscellanea*. Note that `verify_22_at_most_2_per_miss.py` indexes the five generators of a $5$-generated numerical semigroup as `g1, ..., g5`, whereas the Theorem 8.3 scripts (`verify_disj23_*.py`) index them as `g0, ..., g4` (both corresponding to $n_1, \dots, n_5$ in the paper).

## Contents

- `betti_H8_m2_to_6.m2` — Macaulay2 script computing the complete Betti vectors of $k[H_8(m)]$ for $2 \le m \le 6$ over $\mathbb{F}_{32003}$ (Table 4).
- `betti_H9_gluing.m2` — Macaulay2 script computing the complete Betti vectors of $k[H_9(2)]$ and $k[H_9(3)]$ over $\mathbb{F}_{32003}$ and verifying the gluing convolution $b_i(H_9) = b_i(H_8) + b_{i-1}(H_8)$ (Table 4).
- `verify_22_at_most_2_per_miss.py` — Standalone exact-integer verifier for Theorem 8.2 (zero linear programming, zero floating-point arithmetic): verifies all $24$ $F$-forms and $48$ $1$-step bounds symbolically in SymPy, derives all $4{,}344$ non-trivially-negative $3$-term triples from the $6{,}072$ candidate triples (spot-checking every $50$-th triple symbolically in SymPy), and certifies all $13^4 = 28{,}561$ weak exponent orderings ($28{,}255$ direct $Z$-cycles + $306$ pure unit-propagation chains).
- `verify_disj23_laws_and_search.py` — Standalone symbolic (SymPy) verifier for all $560$ disjunctive linear laws across the $9$ exhaustive subfamilies of Theorem 8.3 and unbounded cone branching search (also imported automatically by `verify_disj23_farkas_Q.py` and `verify_disj23_farkas_Z.py`).
- `verify_disj23_farkas_Q.py` — Independent exact rational (`fractions.Fraction`) Farkas dual verifier checking the $27$-cell symmetry coverage and every infeasible leaf across all $9$ subfamilies of Theorem 8.3 ($y \ge 0$, $y^\top A \ge 0$, $y^\top b_{\mathrm{shift}} < 0$ in exact $\mathbb{Q}$ arithmetic).
- `verify_disj23_farkas_Z.py` — Independent exact arbitrary-precision integer (`int`) Farkas dual verifier checking every infeasible leaf across all $9$ subfamilies of Theorem 8.3 in exact $\mathbb{Z}$ arithmetic.

## File checksums (MD5)

| File | MD5 (8-char prefix) |
| :--- | :--- |
| `betti_H8_m2_to_6.m2` | `29e27e2f` |
| `betti_H9_gluing.m2` | `bd021eab` |
| `verify_22_at_most_2_per_miss.py` | `a89b2f8c` |
| `verify_disj23_laws_and_search.py` | `39976aec` |
| `verify_disj23_farkas_Q.py` | `dcac530f` |
| `verify_disj23_farkas_Z.py` | `6745e54f` |

## How to verify

With Python 3 (`sympy`, `numpy`, `scipy`) and Macaulay2 installed, run from inside this directory:

```bash
python3 verify_22_at_most_2_per_miss.py
python3 verify_disj23_laws_and_search.py
python3 verify_disj23_farkas_Q.py
python3 verify_disj23_farkas_Z.py
M2 --script betti_H8_m2_to_6.m2
M2 --script betti_H9_gluing.m2
```

Every script terminates with exit code `0` and prints a pass summary for each checked theorem or table.
