/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GeneralWeightSupport
public import Bresinsky.KoszulEulerCount
public import Bresinsky.HomologyEuler
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Euler sums in the homogeneous tensor complex

Each subset I of the generators occurs in its own length and in precisely
the weights w(I)+s for semigroup exponents s. Double counting these terms
converts the chain Euler sum into the alternating count of translated wedges.
-/

public noncomputable section

namespace Bresinsky.WeightEuler

open GeneralWeightSupport ActualWeightSpace
open scoped Classical

universe u
variable {e : ℕ} (g : Fin e → ℕ)

private theorem weighted_face_count (h : ℕ) :
    ∑ n ∈ Finset.range (e+1), (-1 : ℤ)^n * ((legalFaces g n h).card : ℤ) =
      ∑ I : Finset (Fin e), if Admissible g h I then (-1 : ℤ)^I.card else 0 := by
  classical
  have count (n : ℕ) : (-1 : ℤ)^n * ((legalFaces g n h).card : ℤ) =
      ∑ I : Finset (Fin e), if I.card = n ∧ Admissible g h I then (-1 : ℤ)^n else 0 := by
    have same : legalFaces g n h =
        Finset.univ.filter (fun I : Finset (Fin e) => I.card = n ∧ Admissible g h I) := by
      ext I
      simp [mem_legalFaces]
    rw [same, ← Finset.sum_filter]
    simp [mul_comm]
  simp_rw [count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  have hc : I.card ∈ Finset.range (e+1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (by simpa using Finset.card_le_card (Finset.subset_univ I)))
  rw [Finset.sum_eq_single_of_mem I.card hc]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

private theorem signed_count_at_subset (N : ℕ) (I : Finset (Fin e)) (hw : (∑ i ∈ I, g i) ≤ N) :
    (∑ h ∈ Finset.range (N+1), if Admissible g h I then (-1 : ℤ)^I.card else 0) =
      (-1 : ℤ)^I.card * (KoszulEulerCount.count (MonomialBasis.degrees g) (N-∑ i ∈ I, g i) : ℤ) := by
  classical
  let w := ∑ i ∈ I, g i
  let S := MonomialBasis.degrees g
  have same : (Finset.range (N+1)).filter (fun h => Admissible g h I) =
      (Finset.range (N+1)).filter (fun h => w ≤ h ∧ h-w ∈ S) := by
    apply Finset.filter_congr
    intro h _
    exact Iff.rfl
  have countEq := (congrArg Finset.card same).trans (KoszulEulerCount.count_translates S N w hw)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, countEq]
  exact mul_comm (KoszulEulerCount.count S (N-w) : ℤ) ((-1 : ℤ)^I.card)

/-- Summed over all weights through N, the chain Euler sum vanishes. -/
theorem truncated_chains_zero {c N : ℕ} (he : 2 ≤ e) (hc : ∀ x, c ≤ x → x ∈ MonomialBasis.degrees g)
    (hN : c + ∑ i, g i ≤ N) :
    (∑ h ∈ Finset.range (N+1), ∑ n ∈ Finset.range (e+1),
      (-1 : ℤ)^n * ((legalFaces g n h).card : ℤ)) = 0 := by
  classical
  simp_rw [weighted_face_count]
  rw [Finset.sum_comm]
  have hw (I : Finset (Fin e)) : (∑ i ∈ I, g i) ≤ N := by
    have := Finset.sum_le_sum_of_subset (f := g) (Finset.subset_univ I)
    omega
  simp_rw [signed_count_at_subset g N _ (hw _)]
  simpa only [Finset.powerset_univ] using KoszulEulerCount.alternating_count
    (MonomialBasis.degrees g) he g hc hN

variable (K : Type u) [Field K]

set_option maxRecDepth 8192 in
theorem fixed_weight_euler (h : ℕ) :
    (∑ n ∈ Finset.range (e+1), (-1 : ℤ)^n *
      (Module.finrank K (actualWeightSpace K g n h) : ℤ)) =
      ∑ n ∈ Finset.range (e+1), (-1 : ℤ)^n * ((legalFaces g n h).card : ℤ) := by
  let W := weightComplex K g h
  letI : ∀ n, Module.Finite K (W.X n) := fun n => finite_weightTerm g K n h
  letI : Subsingleton (W.X (e+1)) := higher_weightTerm_subsingleton g K (Nat.lt_succ_self e) h
  calc
    _ = ∑ n ∈ Finset.range (e+1), (-1 : ℤ)^n * (Module.finrank K (W.homology n) : ℤ) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [(actualWeightSpaceEquiv K g n h).finrank_eq]
    _ = ∑ n ∈ Finset.range (e+1), (-1 : ℤ)^n * (Module.finrank K (W.X n) : ℤ) :=
      HomologyEuler.alternating_finrank_homology_eq_of_subsingleton W e
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [show Module.finrank K (W.X n) = (legalFaces g n h).card from finrank_weightTerm g K n h]

/-- The Euler identity for the actual ungraded Betti numbers, through
the final possible nonzero degree e-1. -/
theorem betti_euler (he : 2 ≤ e) (hc : HasConductor (MonomialBasis.degrees g)) :
    (∑ n ∈ Finset.range e, (-1 : ℤ)^n * (TorRanks.bettiNumber K g n : ℤ)) = 0 := by
  obtain ⟨c, mem⟩ := hc
  let N := c + ∑ i, g i
  have hepos : 0 < e := by omega
  have rankSum (n : ℕ) : TorRanks.bettiNumber K g n =
      ∑ h ∈ Finset.range (N+1), Module.finrank K (actualWeightSpace K g n h) := by
    have eq := (finite_and_bettiNumber_eq_sum g K hepos (c := c+1)
      (fun x hx => mem x (by omega)) n).2
    simpa only [N, Nat.add_right_comm] using eq
  have total : (∑ n ∈ Finset.range (e+1), (-1 : ℤ)^n * (TorRanks.bettiNumber K g n : ℤ)) = 0 := by
    simp_rw [rankSum, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [fixed_weight_euler g K]
    exact truncated_chains_zero g he mem (le_refl N)
  rw [Finset.sum_range_succ, bettiNumber_zero_of_top g K hepos (n := e) le_rfl] at total
  simpa using total

end Bresinsky.WeightEuler
