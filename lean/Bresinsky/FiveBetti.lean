/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FiveSystem
public import Bresinsky.FinitePresentation
public import Bresinsky.TorRanks
import Mathlib.Tactic.NormNum

/-! # The five-generator Betti vector

For a symmetric numerical semigroup, Kunz identifies its semigroup ring
as Gorenstein. Self-duality of its minimal resolution gives the rank
reflection below. The zeroth and first ranks and the positive-codimension
Euler identity are recalled in Moscariello and Sammartano, *Open problems
on relations of numerical semigroups*, §§1 and 4.
-/

public section

namespace Bresinsky

universe u

/-- Deduce the vector of the actual Tor dimensions using self-duality and
the signed Euler sum in embedding dimension five. The presentation bound is
an explicit internal premise until the symmetric support estimate is linked. -/
theorem five_betti_vector_of_bound (K : Type u) [Field K] {S : AddSubmonoid ℕ}
    {g : Fin 5 → ℕ} {F : ℤ} (_hs : FiveSystem S g) (hSym : SymmetricAt S F)
    (hBound : presentationNumber g ≤ 60)
    (hZero : TorRanks.bettiNumber K g 0 = 1)
    (hFirst : TorRanks.bettiNumber K g 1 = presentationNumber g)
    (hDual : SymmetricAt S F → ∀ i : ℕ, i < 5 →
      TorRanks.bettiNumber K g i = TorRanks.bettiNumber K g (5-1-i))
    (hEuler : (∑ i ∈ Finset.range 5, (-1 : ℤ)^i * (TorRanks.bettiNumber K g i : ℤ)) = 0) :
    TorRanks.bettiNumber K g 0 = 1 ∧
    TorRanks.bettiNumber K g 1 = presentationNumber g ∧
    TorRanks.bettiNumber K g 2 = 2 * presentationNumber g - 2 ∧
    TorRanks.bettiNumber K g 3 = presentationNumber g ∧
    TorRanks.bettiNumber K g 4 = 1 ∧
    TorRanks.bettiNumber K g 1 ≤ 60 ∧ TorRanks.bettiNumber K g 3 ≤ 60 ∧
    TorRanks.bettiNumber K g 2 ≤ 118 := by
  have h3 : TorRanks.bettiNumber K g 3 = presentationNumber g :=
    (hDual hSym 3 (by decide)).trans hFirst
  have h4 : TorRanks.bettiNumber K g 4 = 1 :=
    (hDual hSym 4 (by decide)).trans hZero
  norm_num [Finset.sum_range_succ, hZero, hFirst, h3, h4] at hEuler
  exact ⟨hZero, hFirst, by omega, h3, h4, hFirst.trans_le hBound, h3.trans_le hBound, by omega⟩

end Bresinsky
