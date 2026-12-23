# Bresinsky's problem (1975) has a negative answer

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v3, 19 pages):**
  - PDF: [paper/Goel_Bresinsky_problem_1975_has_a_negative_answer_v3.pdf](paper/Goel_Bresinsky_problem_1975_has_a_negative_answer_v3.pdf)
  - Public LaTeX source (v3): [tex/Goel_Bresinsky_problem_1975_has_a_negative_answer_v3.tex](tex/Goel_Bresinsky_problem_1975_has_a_negative_answer_v3.tex)
  - Permanent record: https://mathpreprints.org/PVRNE.HNKHA
  - Hexagon: https://hexagonmath.org/2611.01354
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633633
  - Zenodo (v3): https://doi.org/10.5281/zenodo.25550725
- **Expanded companion (v2, 30 pages — *Bresinsky's problem (1975) has a negative answer, and other miscellanea*):**
  - PDF: [paper/Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2.pdf](paper/Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2.pdf)
  - Public LaTeX source (v2): [tex/Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2.tex](tex/Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2.tex)
  - Permanent record: https://mathpreprints.org/VLPFV.BXVZT
  - Hexagon: https://hexagonmath.org/2611.01353
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633631
  - Zenodo (v2): https://doi.org/10.5281/zenodo.25577635
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_bresinsky-1975-problem/tree/main/timestamps)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bresinsky-1975-problem/tree/v1.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-30-000031` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000031&version=1 registers 11 selected statements, covering numerical-semigroup and graded Betti results, on tag https://github.com/david44hello/paper_bresinsky-1975-problem/tree/v1.02/lean ). All 53 checked statements (46 main and 7 Boolean-cube declarations proving the numerical-semigroup and graded Betti results of Theorems 1.1–1.3, Corollary 1.4 including the 473 type bound, and Theorem 1.5 including the 60 symmetric bound, with internal hypotheses of eight intermediate declarations discharged within the same Lean codebase) are proved unconditionally using only Lean's three standard axioms. The 120,005 application via the external type bound 40, the Kunz Gorenstein criterion, completed-ring and nearly Gorenstein interpretations, and all additional expanded-edition results (Theorem 1.6 and Section 7 on the exact minimal presentation and Macaulay2 Betti tables, Theorem 1.7 and Section 8 on the computer-certified symmetric bound 41, and Section 9 open problems) are not formalized as stated.

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_Bresinsky_problem_1975_has_a_negative_answer_v3.pdf`, v3, 19 pages) and expanded companion (`Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2.pdf`, v2).
- `tex/` — public LaTeX sources (`Goel_Bresinsky_problem_1975_has_a_negative_answer_v3.tex`, `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2.tex`, and `figures/`).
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:38:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`expanded-v2`** — [`timestamps/expanded-v2/TIMESTAMP_PROOF.md`](timestamps/expanded-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v2/SHA256SUMS.txt`](timestamps/expanded-v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 18:51:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981347** (`2026-12-23 21:18:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
