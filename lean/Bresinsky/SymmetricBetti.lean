/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.WeightQuotientMatrix
public import Bresinsky.HomologyEuler

/-! # Self-duality of the Betti ranks for a symmetric numerical semigroup -/

public noncomputable section

namespace Bresinsky.SymmetricBetti

open GeneralWeightSupport ActualWeightSpace WeightReflection WeightRelativeRanks WeightQuotientMatrix

set_option maxRecDepth 8192

universe u
variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)

/-- Below the last homological degree, the two relative boundary ranks
become the outgoing and incoming ranks at the reflected degree. -/
private theorem weight_below_top {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F)
    {h : ℕ} (hh : h < cutoff g F) (n : ℕ) (hn : n < e-1) :
    Module.finrank K (actualWeightSpace K g n h) =
      Module.finrank K (actualWeightSpace K g (e-1-n) (cutoff g F-1-h)) := by
  classical
  let t := e-2-n
  let h' := cutoff g F - 1 - h
  let W := weightComplex K g h'
  have lower : t + 1 + (n+1) = e := by dsimp [t]; omega
  have middle : t+1 = e-1-n := by dsimp [t]; omega
  letI : Module.Finite K (simplexObject K e (n+1)) := finite_simplexObject K e (n+1)
  letI : ∀ i : ℕ, Module.Finite K (W.X i) := fun i => finite_weightTerm g K i h'
  have rel := weight_rank_plus_quotient_ranks K g h (show 0 < e by omega) n
  rw [quotient_rank_reflect K g hs hh (n+1) t (by omega),
    quotient_rank_reflect K g hs hh n (t+1) (by omega),
    quotient_dim_reflect K g hs hh (n+1) (t+1) lower] at rel
  have absRank := HomologyEuler.finrank_term W (t+1)
  rw [Nat.add_sub_cancel] at absRank
  have heq : Module.finrank K (actualWeightSpace K g n h) = Module.finrank K (W.homology (t+1)) := by
    exact Nat.add_right_cancel (Nat.add_right_cancel (rel.trans absRank))
  rw [← middle]
  exact heq.trans (actualWeightSpaceEquiv K g (t+1) h').finrank_eq.symm

/-- The endpoint follows from the degree-zero equality in the reflected
fiber. Both ends use the augmented simplex convention. -/
theorem reflected_weight_ranks {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F)
    (he : 2 ≤ e) {h : ℕ} (hh : h < cutoff g F) (n : ℕ) (hn : n < e) :
    Module.finrank K (actualWeightSpace K g n h) =
      Module.finrank K (actualWeightSpace K g (e-1-n) (cutoff g F-1-h)) := by
  by_cases interior : n < e-1
  · exact weight_below_top K g hs hh n interior
  · have ht : n = e-1 := by omega
    let h' := cutoff g F - 1 - h
    have hh' : h' < cutoff g F := by dsimp [h']; omega
    have inv : cutoff g F - 1 - h' = h := by dsimp [h']; omega
    have low := (weight_below_top K g hs hh' 0 (by omega)).symm
    let rankAt := fun i j => Module.finrank K (actualWeightSpace K g i j)
    change rankAt n h = rankAt (e-1-n) h'
    rw [ht, Nat.sub_self]
    change rankAt (e-1) (cutoff g F - 1 - h') = rankAt 0 h' at low
    exact (congrArg (rankAt (e-1)) inv).symm.trans low

/-- Over every field, symmetry of signed semigroup membership implies
reflection of the actual total Tor ranks in degrees zero through e−1. -/
theorem betti_dual {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F) (he : 2 ≤ e)
    (n : ℕ) (hn : n < e) :
    TorRanks.bettiNumber K g n = TorRanks.bettiNumber K g (e-1-n) :=
  total_of_reflected_ranks g K hs (by omega) n
    (fun _ hh => reflected_weight_ranks K g hs he hh n hn)

end Bresinsky.SymmetricBetti
