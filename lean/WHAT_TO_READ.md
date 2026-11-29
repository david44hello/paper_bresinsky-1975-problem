# A guide to the Lean proofs

A presentation of a numerical semigroup records relations between its generators. Write ρ for the least number of relations in such a presentation and t for the number of pseudo-Frobenius gaps. These are the invariants in the Lean theorems. Over a field K the Betti number in degree i is the K-dimension of Tor in degree i over the polynomial ring, with the graded monomial curve ring and the residue field as its two arguments. The ring map sends each variable to the monomial with the corresponding generator as exponent. [Definition of the Betti numbers](Bresinsky/TorRanks.lean)

| Paper result | What the proof establishes | Source |
| --- | --- | --- |
| Theorem 1.1 | The eight-generator family is numerical and symmetric. The proof computes its Frobenius number and shows that each odd gluing adds one generator and exactly one relation to the minimum presentation size. For any bound and each fixed embedding dimension at least eight, it constructs a semigroup exceeding that bound. | [FamilyPresentation](Bresinsky/FamilyPresentation.lean) |
| Theorem 1.2 | Over every field the base family has endpoints one, reflection in degree seven, and lower bounds m−1, m−2 and m−3 in degrees one, two and three. The binomial convolution gives the glued Betti numbers. A single threshold in m gives divergence in all interior degrees at once. | [FocusedBetti](Bresinsky/FocusedBetti.lean) |
| Theorem 1.3 | For a numerical semigroup with five minimal generators, ρ ≤ 5 + 75t². | [FiveQuadratic](Bresinsky/FiveQuadratic.lean) |
| Corollary 1.4 | A uniform bound on t gives a uniform bound on ρ. In the almost-symmetric case the proofs establish t ≤ 473 and ρ ≤ 16,779,680. | [FiveQuadratic](Bresinsky/FiveQuadratic.lean) and [MoscarielloType](Bresinsky/MoscarielloType.lean) |
| Theorem 1.5 | For five minimal generators and signed semigroup symmetry, ρ ≤ 60. Over every field the total Betti vector of the graded ring is (1, ρ, 2ρ−2, ρ, 1), so its middle entry is at most 118. | [FiveSymmetric](Bresinsky/FiveSymmetric.lean) and [FocusedBetti](Bresinsky/FocusedBetti.lean) |

## How the Betti proofs work

The two witness degrees in the paper contribute one-dimensional homogeneous subspaces inside actual Tor. Explicit weight projectors identify those subspaces with the divisor complexes. Their dimensions give the two lower bounds after summing over distinct witnesses. [GradedDivisorRanks](Bresinsky/GradedDivisorRanks.lean) and [DivisorMultiplicity](Bresinsky/DivisorMultiplicity.lean)

The printed proof obtains rank reflection from a self-dual free resolution. The Lean proof pairs a missing simplex face with its complement at the reflected weight. The corresponding boundary matrices have equal rank because they differ by transposition, reindexing and signs. Relative homology then gives the reflected Betti number. A separate finite alternating sum gives the Euler identity. [WeightQuotientMatrix](Bresinsky/WeightQuotientMatrix.lean), [SymmetricBetti](Bresinsky/SymmetricBetti.lean) and [WeightEuler](Bresinsky/WeightEuler.lean)

At each prescribed gluing, the new Tor space in positive degree splits into the old spaces in that degree and the preceding degree. Iteration gives the binomial coefficients in Theorem 1.2. For the almost-symmetric bound, the Lean proof counts the Frobenius gap, at most forty good gaps and at most two further gaps per admissible support pattern. There are exactly 216 such patterns. [SingleGluingBetti](Bresinsky/SingleGluingBetti.lean), [RFPatterns](Bresinsky/RFPatterns.lean) and [MoscarielloType](Bresinsky/MoscarielloType.lean)

## Ring interpretations

Theorem 1.5 in Lean takes signed symmetry of the semigroup as its hypothesis. The corresponding statement for Gorenstein monomial curve rings uses E. Kunz, “The value-semigroup of a one-dimensional Gorenstein ring,” *Proceedings of the American Mathematical Society* 25 (1970), 748–751. The passage from graded Betti numbers to those of the completed local ring uses flatness of completion, as recalled in §2 of the paper. These interpretations are recorded in the [claim map](CLAIM_MAP.tsv). The [proof-step map](PROOF_STEPS.tsv) gives the corresponding locations in the text and the library.

The family constructed in Theorem 1.1 is symmetric and therefore almost symmetric. Applying the same counterexamples to the nearly Gorenstein class uses the classical trace-ideal characterization cited in §2. For a positive tuple generating a cofinite semigroup, the formalization also identifies the top possible Betti number with the number of pseudo-Frobenius gaps. The proof counts the homogeneous components where this top group has dimension one. [TopBettiType](Bresinsky/TopBettiType.lean)

## Checking the proofs

All 118 solution modules built from empty project output. Lean reported the axiom dependencies of 192 distinct declarations across 79 rows of the claim map. Every reported axiom belongs to the three permitted by the release. Eleven rows have no Lean declaration and are identified in the map. [Kernel axiom audit](AUDIT.md)

The verification command builds the library and compares the mapped declarations with the recorded axiom audit. Lake comparator accepted all 46 main statements and all seven cube statements in both standard and paranoid mode. Nanoda 0.4.32 accepted the solution in each of the four runs. Within each selection, fresh builds in the two modes produced identical challenge and solution exports. The cube challenge uses separate imports so it can state the cube results without importing their proofs. [Verification command](README.md) · [Main selection](../comparator/comparator.json) · [Cube selection](../comparator/cube.json)

The kernel replay accepted all 117 modules that declare constants. The root module contains only imports. Lean’s checker, its paranoid checker, lean4lean, nanoda, con-leche and con-ron each accepted the same export of 2,267 safe local declarations and their dependencies, comprising 31,040 records. Six additional declarations were checked in the module replay only. Bundled nanoda reported zero type-checking errors and one pretty-printer diagnostic. [Replay script](scripts/kernel_replay.sh)

To run the statement comparisons on Linux with Lake and Bubblewrap, start at the repository root. Use a temporary project so the statement files stay separate from the proof library. Each configuration is checked in both modes.

```sh
project=$(mktemp -d)
cp -R lean/Bresinsky lean/Bresinsky.lean lean/lean-toolchain lean/lake-manifest.json "$project/"
cp comparator/*.lean comparator/*.json comparator/lakefile.toml "$project/"
(
  set -e
  cd "$project"
  for config in comparator.json cube.json; do
    lake comparator --config="$config"
    lake comparator --config="$config" --paranoid
  done
)
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
