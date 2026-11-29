/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GradedDivisorRanks
public import Bresinsky.DivisorSupport
public import Bresinsky.BettiBase
public import Bresinsky.WeightDecomposition
public import Bresinsky.FiniteProjectorRanks
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Finite support of the graded multiplicities for the cube semigroup

In Koszul degree j+2 the weight-h summand is the reduced divisor homology
in degree j+1. It vanishes in gaps and whenever h exceeds a uniform bound.
-/

@[expose] public noncomputable section

namespace Bresinsky.DivisorMultiplicity

open ActualWeightSpace

universe u
variable (K : Type u) [Field K]

theorem finite_weight (m h j : ℕ) :
    Module.Finite K (actualWeightSpace K (gen m) (j+2) h) := by
  letI := DivisorSupport.finite_homology K m h (j+1)
  exact FiniteDimensional.of_injective
    (GradedDivisorRanks.actualWeightSpaceEquivDivisor K m h j).toLinearMap
    (GradedDivisorRanks.actualWeightSpaceEquivDivisor K m h j).injective

theorem projector_zero_of_trivial_divisor (m h j : ℕ)
    [Subsingleton (DivisorHomology.ReducedDivisorHomology K m h (j+1))] :
    actualTorProjector K (gen m) (j+2) h = 0 := by
  let P := actualTorProjector K (gen m) (j+2) h
  letI : Subsingleton ↥P.range :=
    (GradedDivisorRanks.actualWeightSpaceEquivDivisor K m h j).toEquiv.subsingleton
  apply LinearMap.ext
  intro x
  exact congrArg (fun y : P.range => y.val) (Subsingleton.elim (P.rangeRestrict x) 0)

/-- One cutoff works in every homological degree at least two. -/
theorem exists_cutoff (m : ℕ) : ∃ C : ℕ, ∀ h, C ≤ h → ∀ j : ℕ,
    actualTorProjector K (gen m) (j+2) h = 0 ∧
      Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h (j+1)) = 0 := by
  obtain ⟨c, hc⟩ := hasConductor_of_finite_complement (cube_cofinite m)
  refine ⟨c + ∑ i, gen m i, ?_⟩
  intro h hh j
  letI := DivisorSupport.trivial_of_large_degree K hc hh (j+1)
  exact ⟨projector_zero_of_trivial_divisor K m h j, Module.finrank_zero_of_subsingleton⟩

/-- Write the bounded sum of divisor ranks as the finite multiplicity function
used by the lower-bound theorem. -/
theorem multiplicity_of_rank_sum (m j C : ℕ)
    (hz : ∀ h, C ≤ h →
      Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h (j+1)) = 0)
    (hsum : TorRanks.bettiNumber K (gen m) (j+2) =
      ∑ h ∈ Finset.range C, Module.finrank K (actualWeightSpace K (gen m) (j+2) h)) :
    BrunsHerzogMultiplicity K m (j+1) := by
  classical
  let d := fun h => Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h (j+1))
  let β := Finsupp.onFinset (Finset.range C) d (by
    intro h hh
    exact Finset.mem_range.mpr (lt_of_not_ge (fun hlarge => hh (hz h hlarge))))
  refine ⟨β, fun _ _ => rfl, ?_, ?_⟩
  · intro h hh
    letI := DivisorSupport.trivial_of_gap K hh (j+1)
    exact Module.finrank_zero_of_subsingleton
  · calc
      _ = ∑ h ∈ Finset.range C, Module.finrank K (actualWeightSpace K (gen m) (j+2) h) := hsum
      _ = ∑ h ∈ Finset.range C, d h := Finset.sum_congr rfl
        (fun h _ => (GradedDivisorRanks.actualWeightSpaceEquivDivisor K m h j).finrank_eq)
      _ = β.sum (fun _ multiplicity => multiplicity) :=
        (Finsupp.sum_of_support_subset β Finsupp.support_onFinset_subset
          (fun _ multiplicity => multiplicity) (fun _ _ => rfl)).symm

/-- Actual total Tor rank equals the sum of the divisor ranks, including
the two cases used for the lower bounds in Theorem 1.2. -/
theorem multiplicity (m j : ℕ) : BrunsHerzogMultiplicity K m (j+1) := by
  obtain ⟨C, hc⟩ := exists_cutoff K m
  let P := actualTorProjector K (gen m) (j+2)
  have orth : Pairwise (fun h k => (P h).comp (P k) = 0) := by
    intro h k hne
    exact LinearMap.ext fun x => WeightDecomposition.projector_orthogonal K (gen m) (j+2) hne x
  have ranks := FiniteProjectorRanks.finite_and_finrank_eq_sum_range K P C orth
    (actualTorProjector_idempotent K (gen m) (j+2))
    (WeightDecomposition.exists_sum_projectors K (gen m) (j+2))
    (fun h hh => (hc h hh j).1) (fun h => finite_weight K m h j)
  exact multiplicity_of_rank_sum K m j C (fun h hh => (hc h hh j).2) ranks.2

/-- The second total Betti lower bound over any field, using the actual
homogeneous components and their finite decomposition. -/
theorem b2_lower (m : ℕ) (hm : 2 ≤ m) : m-2 ≤ TorRanks.bettiNumber K (gen m) 2 :=
  BettiLower.b2_lower K m hm (multiplicity K m 0)

/-- The third total Betti lower bound over any field. -/
theorem b3_lower (m : ℕ) (hm : 2 ≤ m) : m-3 ≤ TorRanks.bettiNumber K (gen m) 3 :=
  BettiLower.b3_lower K m hm (multiplicity K m 1)

/-- At Koszul degree eight and above the cycle space vanishes at every
weight. Finite decomposition then kills every class in actual Tor. -/
theorem betti_tail (m i : ℕ) (hi : 8 ≤ i) : TorRanks.bettiNumber K (gen m) i = 0 := by
  let j := i - 2
  have hj : 7 ≤ j+1 := by dsimp [j]; omega
  have hi' : i = j+2 := by dsimp [j]; omega
  rw [hi']
  have allP (h : ℕ) : actualTorProjector K (gen m) (j+2) h = 0 := by
    letI := DivisorSupport.trivial_of_top_degree K m h (j+1) hj
    exact projector_zero_of_trivial_divisor K m h j
  have allZero (x : TorRanks.actualTorSpace K (gen m) (j+2)) : x = 0 := by
    obtain ⟨s, hs⟩ := WeightDecomposition.exists_sum_projectors K (gen m) (j+2) x
    simpa only [allP, LinearMap.zero_apply, Finset.sum_const_zero] using hs.symm
  letI : Subsingleton (TorRanks.actualTorSpace K (gen m) (j+2)) :=
    ⟨fun x y => (allZero x).trans (allZero y).symm⟩
  exact Module.finrank_zero_of_subsingleton

end Bresinsky.DivisorMultiplicity
