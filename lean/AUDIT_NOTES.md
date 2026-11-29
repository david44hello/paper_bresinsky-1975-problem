# Scope of the formalization

The maps follow the focused edition of *Bresinsky's problem (1975) is false*. The expanded edition, *Bresinsky's problem (1975) is false, and other miscellanea*, states the same five main results on the same numerical-semigroup domains.

| Edition | Version | Pages | TeX MD5 | PDF MD5 |
| --- | --- | ---: | --- | --- |
| Focused | 1.00 | 19 | `11ed2e204612fcfaff776f00173b5371` | `4b0f90c10f9b97cccc8a87f2a46c28b4` |
| Expanded | 1.00 | 30 | `24d3ffaaa8b2e85482658531fc3e60f4` | `dc15638ee816723f1a69731f19cc4de0` |

Both maps give inclusive source lines. The first file and line columns locate each entry in the focused text or its figures. The last two columns locate matching passages in the expanded edition. The Edition row gives the title and first-page note locations for each edition. The expanded edition offers further results in Sections 7 and 8. The Lean proof scope is the five main results specified in the first-page note of both editions.

The main entries are Theorem 1.1, Theorem 1.2 and its simultaneous divergence consequence, Theorem 1.3, both parts of Corollary 1.4, and the presentation and Betti conclusions of Theorem 1.5. Each uses the domain hypotheses in the corresponding statement. The proofs of the five-generator results use an ordered tuple enumerating the minimal generators. The type is the cardinality of the signed pseudo-Frobenius set. The presentation number minimizes the number of pairs generating the actual weighted-degree congruence.

The family and five-generator Betti proofs take an arbitrary field. The formal graded ring is the polynomial quotient for the monomial parameterization, and its Betti numbers are dimensions of Tor. The ring-theoretic consequences use Kunz's symmetry criterion, the invariance of total Betti numbers under flat completion, and the inclusion of symmetric examples in the nearly Gorenstein class for the corresponding open-problem formulation. The printed references, the mathematical domains, and the amounts proved in Lean for each supporting claim are given in the [claim map](CLAIM_MAP.tsv).

Several internal lemmas formulate classical identities as hypotheses so their numerical consequences can be used independently. The final family and five-generator statements construct the required rank identities. The comparison includes both these final results and a number of conditional intermediate lemmas. For example, `Bresinsky.glued_betti_convolution` takes the one-step gluing identity, while `Bresinsky.glued_betti_convolution_unconditional` supplies it for the family by constructing the corresponding Tor equivalences.

The proof of the type bound in Corollary 1.4 counts an explicit finite set of row-factorization patterns. Its finite calculation is checked by the Lean kernel. The proof of the sharper symmetric estimate in Theorem 1.5 uses the support partitions and the two order bounds in §6.

The [proof-step map](PROOF_STEPS.tsv) distinguishes the paper's argument, an alternative formal proof of the same conclusion, and external background. The map includes quoted literature and open questions in the discussion. The [axiom report](AUDIT.md) lists the kernel dependencies of the mapped Lean declarations individually.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
