<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-11-30-000031](https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000031&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered November 30, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bresinsky-1975-problem/
<!-- LIVE-LINKS-END -->

# Bresinsky's problem (1975) is false

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bresinsky-1975-problem).

For each embedding dimension at least eight, the proofs construct a family of symmetric numerical semigroups with unbounded minimal presentation size. Over every field, all interior Betti numbers grow together along that family. In embedding dimension five, the proofs bound the presentation size in terms of type and give an upper bound of 60 in the symmetric case.

The Lean statements use numerical semigroups and the graded monomial curve ring. The paper uses Kunz's criterion for the Gorenstein interpretation and flatness of completion for the completed local ring. The [guide](WHAT_TO_READ.md) identifies the precise statements and the proofs.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
