# Bresinsky's problem (1975) has a negative answer

The paper: https://doi.org/10.5281/zenodo.24633633 · [Expanded companion](https://doi.org/10.5281/zenodo.24633631)

## What is in this repository

- [lean/](lean/) — Lean 4 statements and unconditional proofs (from Lean's three standard axioms alone) of Theorems 1.1–1.3, Corollary 1.4 (including $t(S) \le 473$), and Theorem 1.5 on their stated numerical-semigroup domains, together with the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map, and check script.
- [comparator/](comparator/) — independently specified theorem statements and configuration for comparing them against the proof library with `lake comparator`.
- [programs/](programs/) — standalone symbolic and exact-arithmetic verification scripts (Python/SymPy and Macaulay2) accompanying Sections 7.4, 8.2, and 8.3 of the expanded paper.

## How to verify

- **Lean 4 proofs:** install `elan`, Git, Bash, and Python 3, then run `bash scripts/check.sh` inside [lean/](lean/) (see [lean/README.md](lean/README.md)).
- **Ancillary scripts:** with Python 3 (`sympy`, `numpy`, `scipy`) and Macaulay2 installed, run the commands listed in [programs/README.md](programs/README.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
