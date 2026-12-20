# Bresinsky's problem (1975) has a negative answer

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper & Registry (v2, December 20, 2026)

- **Focused paper (v2, 20 pages):** [paper/Goel_Bresinsky_problem_1975_has_a_negative_answer_v2.pdf](paper/Goel_Bresinsky_problem_1975_has_a_negative_answer_v2.pdf)
- **Public LaTeX source (v2):** [tex/Goel_Bresinsky_problem_1975_has_a_negative_answer_v2.tex](tex/Goel_Bresinsky_problem_1975_has_a_negative_answer_v2.tex)
- **Hexagon:** https://hexagonmath.org/2611.01354
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24633633
- **Zenodo (v2):** https://doi.org/10.5281/zenodo.25457788
- **Expanded companion:** https://doi.org/10.5281/zenodo.24633631
- **Palomar Registry (`PALOMAR-2026-11-30-000031` v1):** https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000031&version=1 (anchored at tag [`v1.02`](https://github.com/david44hello/paper_bresinsky-1975-problem/tree/v1.02/lean))
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_bresinsky-1975-problem/tree/main/timestamps)

Version v2 standardizes the front-page Lean verification wording and public chronology; the mathematics and Lean 4 formalization are unchanged.

## What is in this repository

- `paper/` — frozen PDF of the focused paper (`Goel_Bresinsky_problem_1975_has_a_negative_answer_v2.pdf`, v2, 20 pages).
- `tex/` — public LaTeX source (`Goel_Bresinsky_problem_1975_has_a_negative_answer_v2.tex` and `figures/`, v2).
- [lean/](lean/) — Lean 4 statements and unconditional proofs (pinned at tag [`v1.00`](https://github.com/david44hello/paper_bresinsky-1975-problem/tree/v1.00/lean); from Lean's three standard axioms alone) of Theorems 1.1–1.3, Corollary 1.4 (including t(S) ≤ 473), and Theorem 1.5 on their stated numerical-semigroup domains, together with `lean/README.md`, claim map, and check script.
- [comparator/](comparator/) — independently specified theorem statements and configuration for comparing them against the proof library with `lake comparator`.
- [programs/](programs/) — standalone symbolic and exact-arithmetic verification scripts (Python/SymPy and Macaulay2) accompanying Sections 7.4, 8.2, and 8.3 of the expanded paper.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## How to verify

- **Lean 4 proofs:** install `elan`, Git, Bash, and Python 3, then run `bash scripts/check.sh` inside [lean/](lean/) (see [lean/README.md](lean/README.md)).
- **Ancillary scripts:** with Python 3 (`sympy`, `numpy`, `scipy`) and Macaulay2 installed, run the commands listed in [programs/README.md](programs/README.md).

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/`, `comparator/`, and `programs/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (141 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:28:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
