/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FamilyBettiDerived
public import Bresinsky.SingleGluingBetti
public import Bresinsky.SymmetricBetti
public import Bresinsky.WeightEuler

/-! # Total Betti statements for the cube family and the symmetric five-generator case -/

public section

namespace Bresinsky.FocusedBetti

open TorRanks (bettiNumber)

universe u
variable (K : Type u) [Field K]

theorem cubeInputs {m : ℕ} (hm : 2 ≤ m) : FamilyBettiInputs K m :=
  familyBettiInputs_of_duality_gluing K hm
    (fun hs i hi => SymmetricBetti.betti_dual K (gen m) hs (by decide) i hi)
    (singleGluingBettiInput K hm)

/-- Theorem 1.2, including the base bounds, the convolution, both endpoints
and a common lower bound for all interior degrees. -/
theorem family {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    BaseBettiBounds K m ∧
    (∀ i : ℕ, bettiNumber K (gluedGen m r) i =
      ∑ j ∈ Finset.range (r+1), r.choose j * extendedBetti K (gen m) ((i : ℤ)-j)) ∧
    bettiNumber K (gluedGen m r) 0 = 1 ∧ bettiNumber K (gluedGen m r) (r+7) = 1 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ r+6 → m-3 ≤ bettiNumber K (gluedGen m r) i) :=
  focused_theorem_1_2 K hm (cubeInputs K hm) r

theorem divergence (e : ℕ) (he : 8 ≤ e) :
    ∀ threshold : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ i : ℕ, 1 ≤ i → i ≤ e-2 → threshold < bettiNumber K (gluedGen m (e-8)) i :=
  all_interior_betti_diverge K e he (fun _ hm => cubeInputs K hm)

/-- Theorem 1.5 for the actual total Tor ranks of a symmetric five-generator ring. -/
theorem five {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hs : SymmetricAt S F) :
    bettiNumber K g 0 = 1 ∧ bettiNumber K g 1 = presentationNumber g ∧
    bettiNumber K g 2 = 2 * presentationNumber g - 2 ∧ bettiNumber K g 3 = presentationNumber g ∧
    bettiNumber K g 4 = 1 ∧ bettiNumber K g 1 ≤ 60 ∧ bettiNumber K g 3 ≤ 60 ∧
    bettiNumber K g 2 ≤ 118 := by
  have heq : MonomialBasis.degrees g = S := hg.generates
  refine five_betti_of_duality_euler K hg hs ?_ ?_
  · intro h i hi
    exact SymmetricBetti.betti_dual K g (heq.symm ▸ h) (by decide) i hi
  · exact WeightEuler.betti_euler g K (by decide)
      (heq.symm ▸ hasConductor_of_finite_complement hg.finite_complement)

end Bresinsky.FocusedBetti
