/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.BettiLower
public import Bresinsky.GluedBetti
import Mathlib.Tactic.IntervalCases

/-!
# The base Betti numbers in focused Theorem 1.2(1)

Moscariello–Sammartano, *Open problems on relations of numerical semigroups*,
§§1, 4, record the zeroth and first Betti identities and Gorenstein duality.
Kunz's symmetry criterion applies to the symmetric numerical semigroup
`H8 m`. The three local hypotheses below state these numerical inputs for
the actual Tor ranks. The two Bruns–Herzog inputs are the specializations of
Proposition 1.1(2) and its preceding graded decomposition used in `BettiLower`.
-/

@[expose] public section

namespace Bresinsky

open TorRanks

universe u

/-- The numerical Bruns–Herzog input for one field, semigroup, and homology degree. -/
abbrev BrunsHerzogMultiplicity (K : Type u) [Field K] (m j : ℕ) : Prop :=
  ∃ β : ℕ →₀ ℕ,
    (∀ h ∈ H8 m, β h = Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h j)) ∧
    (∀ h ∉ H8 m, β h = 0) ∧
    bettiNumber K (gen m) (j + 1) = β.sum (fun _ multiplicity => multiplicity)

/-- The endpoints, dualities, and lower bounds for the actual eight-generator presentation. -/
structure BaseBettiBounds (K : Type u) [Field K] (m : ℕ) : Prop where
  left : bettiNumber K (gen m) 0 = 1
  right : bettiNumber K (gen m) 7 = 1
  dual : ∀ i : ℕ, i < 8 → bettiNumber K (gen m) i = bettiNumber K (gen m) (7 - i)
  first : m - 1 ≤ bettiNumber K (gen m) 1
  second : m - 2 ≤ bettiNumber K (gen m) 2
  third : m - 3 ≤ bettiNumber K (gen m) 3
  interior : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → m - 3 ≤ bettiNumber K (gen m) i

/-- Focused Theorem 1.2(1), conditional on the five local numerical inputs. -/
theorem focused_theorem_1_2_base (K : Type u) [Field K] (m : ℕ) (hm : 2 ≤ m)
    (hZero : bettiNumber K (gen m) 0 = 1)
    (hFirst : bettiNumber K (gen m) 1 = presentationNumber (gen m))
    (hDual : SymmetricAt (H8 m) (cubeF m) → ∀ i : ℕ, i < 8 →
      bettiNumber K (gen m) i = bettiNumber K (gen m) (7 - i))
    (hBH1 : BrunsHerzogMultiplicity K m 1)
    (hBH2 : BrunsHerzogMultiplicity K m 2) : BaseBettiBounds K m := by
  have dual := hDual (H8_symmetricAt hm)
  have h1 := (H8_presentationNumber_lower m).trans_eq hFirst.symm
  have h2 := BettiLower.b2_lower K m hm hBH1
  have h3 := BettiLower.b3_lower K m hm hBH2
  refine ⟨hZero, (dual 7 (by decide)).trans hZero, dual, h1, h2, h3, ?_⟩
  intro i hlo hhi
  have h1' := (show m - 3 ≤ m - 1 by omega).trans h1
  have h2' := (show m - 3 ≤ m - 2 by omega).trans h2
  interval_cases i
  · exact h1'
  · exact h2'
  · exact h3
  · exact h3.trans_eq (dual 4 (by decide)).symm
  · exact h2'.trans_eq (dual 5 (by decide)).symm
  · exact h1'.trans_eq (dual 6 (by decide)).symm

/-- The interior estimate with integer subtraction, including the case `m = 2`. -/
theorem BaseBettiBounds.interior_int {K : Type u} [Field K] {m : ℕ}
    (baseRow : BaseBettiBounds K m) (i : ℕ) (hlo : 1 ≤ i) (hhi : i ≤ 6) :
    (m : ℤ) - 3 ≤ (bettiNumber K (gen m) i : ℤ) := by
  have h := baseRow.interior i hlo hhi
  omega

/-- Add the support bound in degrees at least eight to start the gluing recurrence. -/
theorem BaseBettiBounds.rowBounds {K : Type u} [Field K] {m : ℕ}
    (baseRow : BaseBettiBounds K m)
    (hTail : ∀ i : ℕ, 8 ≤ i → bettiNumber K (gen m) i = 0) :
    BettiRecurrence.RowBounds m 0 (extendedBetti K (gen m)) := by
  constructor
  · intro i hi
    rcases hi with hneg | hhigh
    · exact extendedBetti_neg K (gen m) hneg
    · rw [extendedBetti, if_neg (show ¬ i < 0 by omega)]
      exact hTail i.toNat (by omega)
  · exact (extendedBetti_nat K (gen m) 0).trans baseRow.left
  · exact (extendedBetti_nat K (gen m) 7).trans baseRow.right
  · intro i hlo hhi
    rw [extendedBetti, if_neg (show ¬ i < 0 by omega)]
    exact baseRow.interior i.toNat (by omega) (by omega)

end Bresinsky
