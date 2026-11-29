/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ReleasePrior
public import ReleaseAuxiliary
public import Bresinsky.BettiSupport

@[expose] public section

namespace Bresinsky
open TorRanks (bettiNumber)
universe u

namespace FocusedBetti
variable (K : Type u) [Field K]

theorem family {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    BaseBettiBounds K m ∧
    (∀ i : ℕ, bettiNumber K (gluedGen m r) i =
      ∑ j ∈ Finset.range (r+1), r.choose j * extendedBetti K (gen m) ((i : ℤ)-j)) ∧
    bettiNumber K (gluedGen m r) 0 = 1 ∧ bettiNumber K (gluedGen m r) (r+7) = 1 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ r+6 → m-3 ≤ bettiNumber K (gluedGen m r) i) := by
  sorry

theorem divergence (e : ℕ) (he : 8 ≤ e) :
    ∀ threshold : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ i : ℕ, 1 ≤ i → i ≤ e-2 → threshold < bettiNumber K (gluedGen m (e-8)) i := by
  sorry

theorem five {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hs : SymmetricAt S F) :
    bettiNumber K g 0 = 1 ∧ bettiNumber K g 1 = presentationNumber g ∧
    bettiNumber K g 2 = 2 * presentationNumber g - 2 ∧ bettiNumber K g 3 = presentationNumber g ∧
    bettiNumber K g 4 = 1 ∧ bettiNumber K g 1 ≤ 60 ∧ bettiNumber K g 3 ≤ 60 ∧
    bettiNumber K g 2 ≤ 118 := by
  sorry

end FocusedBetti
namespace MoscarielloType

theorem type_le {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ} (hg : FiveSystem S g)
    (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F) (ha : AlmostSymmetricAt S F) :
    semigroupType S ≤ 473 := by
  sorry

theorem presentation_le {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ} (hg : FiveSystem S g)
    (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F) (ha : AlmostSymmetricAt S F) :
    presentationNumber g ≤ 16779680 := by
  sorry

end MoscarielloType

theorem focused_theorem_1_2_base (K : Type u) [Field K] (m : ℕ) (hm : 2 ≤ m)
    (hZero : bettiNumber K (gen m) 0 = 1)
    (hFirst : bettiNumber K (gen m) 1 = presentationNumber (gen m))
    (hDual : SymmetricAt (H8 m) (cubeF m) → ∀ i : ℕ, i < 8 →
      bettiNumber K (gen m) i = bettiNumber K (gen m) (7 - i))
    (hBH1 : BrunsHerzogMultiplicity K m 1) (hBH2 : BrunsHerzogMultiplicity K m 2) :
    BaseBettiBounds K m := by sorry

namespace DivisorMultiplicity
variable (K : Type u) [Field K]
theorem b2_lower (m : ℕ) (hm : 2 ≤ m) : m-2 ≤ bettiNumber K (gen m) 2 := by sorry
theorem b3_lower (m : ℕ) (hm : 2 ≤ m) : m-3 ≤ bettiNumber K (gen m) 3 := by sorry
theorem betti_tail (m i : ℕ) (hi : 8 ≤ i) : bettiNumber K (gen m) i = 0 := by sorry
end DivisorMultiplicity

namespace FirstBetti
theorem first_eq_presentation (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)
    (hg : ∀ i, 0 < g i) (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    bettiNumber K g 1 = presentationNumber g := by sorry
end FirstBetti

theorem glued_betti_convolution_unconditional (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m)
    (r : ℕ) (i : ℤ) :
    extendedBetti K (gluedGen m r) i =
      ∑ j ∈ Finset.range (r+1), r.choose j * extendedBetti K (gen m) (i-(j : ℤ)) := by sorry

namespace WeightEuler
theorem betti_euler {e : ℕ} (g : Fin e → ℕ) (K : Type u) [Field K] (he : 2 ≤ e)
    (hc : HasConductor (MonomialBasis.degrees g)) :
    (∑ n ∈ Finset.range e, (-1 : ℤ)^n * (bettiNumber K g n : ℤ)) = 0 := by sorry
end WeightEuler

namespace SymmetricBetti
theorem betti_dual (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ) {F : ℤ}
    (hs : SymmetricAt (MonomialBasis.degrees g) F) (he : 2 ≤ e) (n : ℕ) (hn : n < e) :
    bettiNumber K g n = bettiNumber K g (e-1-n) := by sorry
end SymmetricBetti

namespace FocusedBetti
theorem cubeInputs (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m) :
    FamilyBettiInputs K m := by sorry
end FocusedBetti

theorem presentationNumber_eq_disconnected_component_sum {e : ℕ} {g : Fin e → ℕ}
    (hg : ∀ i, 0 < g i) (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    presentationNumber g = ∑ h ∈ (finite_disconnected_degrees g hc).toFinset,
      (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1) := by sorry

theorem mixed_bound_all_partitions (g : Fin 5 → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) (s : Finset ℕ)
    {A B : Partitions.Block} {o : Fin 5} (hv : ValidBlockPair A B o)
    (hs : ∀ h ∈ s, InMixed g h A B o) :
    s.card ≤ 5 * semigroupType (AddSubmonoid.closure (Set.range g)) ^ 2 := by sorry

theorem symmetry_of_paired_residues {S : AddSubmonoid ℕ} {g wMax : ℕ} (hg : g ∈ S)
    (gap : ¬ IntMem S ((wMax : ℤ) - g))
    (pairs : ∀ z : ℤ, ∃ w ∈ S, ∃ v ∈ S, w + v = wMax ∧ (g : ℤ) ∣ (w : ℤ) - z) :
    SymmetricAt S ((wMax : ℤ)-g) ∧ IsGreatest {z : ℤ | ¬ IntMem S z} ((wMax : ℤ)-g) := by sorry

end Bresinsky
