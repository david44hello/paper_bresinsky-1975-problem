/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GluingTensorHomology
public import Bresinsky.GeneralWeightSupport
public import Bresinsky.GluedBetti
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The one-step Betti recurrence for the actual glued family -/

@[expose] public noncomputable section

set_option maxRecDepth 8192

namespace Bresinsky

open TorRanks (actualTorSpace bettiNumber)
open GluingTensorHomotopy (Factor)
open GluingTensorHomology (actualTorSuccEquiv actualTorZeroEquiv)

universe u
variable (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m)

include hm

def familyFactor (r : ℕ) : Factor (gluedGen m r) (gluingFactor m r) := by
  classical
  let h := gluingFactor_sub_first hm r
  refine ⟨0, Fin.zero_le, ⟨h.choose, ?_⟩, h.choose_spec.2⟩
  change h.choose ∈ AddSubmonoid.closure (Set.range (gluedGen m r))
  rw [family_generates hm r]
  exact h.choose_spec.1

private theorem familyTorFinite (r n : ℕ) : Module.Finite K (actualTorSpace K (gluedGen m r) n) := by
  obtain ⟨b,hb⟩ := (family_cofinite hm r).bddAbove
  have hc (x : ℕ) (hx : b+1 ≤ x) : x ∈ MonomialBasis.degrees (gluedGen m r) := by
    change x ∈ AddSubmonoid.closure (Set.range (gluedGen m r))
    rw [family_generates hm r]
    by_contra h
    have hle : x ≤ b := hb h
    omega
  exact (GeneralWeightSupport.finite_and_bettiNumber_eq_sum (gluedGen m r) K (by omega) hc n).1

/-- The positive-degree equivalence uses multiplication by the gluing monomial
on the polynomial Koszul resolution. -/
def gluedTorSuccEquiv (r n : ℕ) :
    actualTorSpace K (gluedGen m (r+1)) (n+1) ≃ₗ[K]
      (actualTorSpace K (gluedGen m r) (n+1) × actualTorSpace K (gluedGen m r) n) :=
  actualTorSuccEquiv K (familyFactor hm r) (gluingFactor_odd m r) n

def gluedTorZeroEquiv (r : ℕ) :
    actualTorSpace K (gluedGen m (r+1)) 0 ≃ₗ[K] actualTorSpace K (gluedGen m r) 0 :=
  actualTorZeroEquiv K (g := gluedGen m r) (d := gluingFactor m r) (gluedGen_positive hm r)
    (gluedGen_positive hm (r+1) 0)

theorem glued_betti_adjacent (r n : ℕ) :
    bettiNumber K (gluedGen m (r+1)) (n+1) =
      bettiNumber K (gluedGen m r) (n+1) + bettiNumber K (gluedGen m r) n := by
  letI := familyTorFinite K hm r (n+1)
  letI := familyTorFinite K hm r n
  exact (gluedTorSuccEquiv K hm r n).finrank_eq.trans (Module.finrank_prod ..)

/-- The one-step premise in the earlier convolution theorem, for every field. -/
theorem singleGluingBettiInput : SingleGluingBettiInput K m := by
  intro r
  dsimp only
  intro _ _ _ _ _ i
  cases i with
  | zero =>
    simp [ZerothBetti.bettiNumber_zero K _ (gluedGen_positive hm (r+1)),
      ZerothBetti.bettiNumber_zero K _ (gluedGen_positive hm r)]
  | succ n =>
    simpa [Nat.mul_add, mul_ite, Finset.sum_add_distrib, Finset.mem_range] using
      glued_betti_adjacent K hm r n

theorem glued_betti_convolution_unconditional (r : ℕ) (i : ℤ) :
    extendedBetti K (gluedGen m r) i =
      ∑ j ∈ Finset.range (r+1), r.choose j * extendedBetti K (gen m) (i-(j : ℤ)) :=
  glued_betti_convolution K hm (singleGluingBettiInput K hm) r i

end Bresinsky
