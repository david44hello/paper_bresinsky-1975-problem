/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.BettiBase
public import Bresinsky.GluedBetti

/-! # Simultaneous interior Betti growth for the specified glued rings -/

@[expose] public section

namespace Bresinsky

open TorRanks (bettiNumber)
universe u

/-- Local published numerical inputs for one coefficient field and one
parameter. The two homology inputs are Bruns–Herzog, §1, Proposition 1.1(2).
The rank identifications and support are recalled in Moscariello–Sammartano,
§1. The duality uses Kunz and self-duality of the Gorenstein resolution,
as in their §4. The gluing input is Gimenez–Srinivasan, Corollary 3.2. -/
structure FamilyBettiInputs (K : Type u) [Field K] (m : ℕ) : Prop where
  hZero : bettiNumber K (gen m) 0 = 1
  hFirst : bettiNumber K (gen m) 1 = presentationNumber (gen m)
  hTail : ∀ i : ℕ, 8 ≤ i → bettiNumber K (gen m) i = 0
  hDual : SymmetricAt (H8 m) (cubeF m) → ∀ i : ℕ, i < 8 →
    bettiNumber K (gen m) i = bettiNumber K (gen m) (7-i)
  hBH1 : BrunsHerzogMultiplicity K m 1
  hBH2 : BrunsHerzogMultiplicity K m 2
  hGS : SingleGluingBettiInput K m

/-- Focused Theorem 1.2 at embedding dimension 8+r. The signed index
in the base row gives zero whenever the shift passes below degree zero. -/
theorem focused_theorem_1_2 (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m)
    (H : FamilyBettiInputs K m) (r : ℕ) :
    BaseBettiBounds K m ∧
    (∀ i : ℕ, bettiNumber K (gluedGen m r) i =
      ∑ j ∈ Finset.range (r+1), r.choose j * extendedBetti K (gen m) ((i : ℤ)-j)) ∧
    bettiNumber K (gluedGen m r) 0 = 1 ∧
    bettiNumber K (gluedGen m r) (r+7) = 1 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ r+6 → m-3 ≤ bettiNumber K (gluedGen m r) i) := by
  have baseRow := focused_theorem_1_2_base K m hm H.hZero H.hFirst H.hDual H.hBH1 H.hBH2
  have bounds := BettiRecurrence.rowBounds (b := fun s => extendedBetti K (gluedGen m s))
    (glued_betti_step K hm H.hGS) (baseRow.rowBounds H.hTail) r
  refine ⟨baseRow, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (extendedBetti_nat K (gluedGen m r) i).symm.trans
      (glued_betti_convolution K hm H.hGS r (i : ℤ))
  · exact (extendedBetti_nat K (gluedGen m r) 0).symm.trans bounds.left
  · have hend : extendedBetti K (gluedGen m r) ((r+7 : ℕ) : ℤ) = 1 := by
      rw [show ((r+7 : ℕ) : ℤ) = (r : ℤ)+7 by omega]
      exact bounds.right
    simpa only [extendedBetti_nat] using hend
  · intro i hlow hhigh
    have hi := bounds.interior (i : ℤ) (by omega) (by omega)
    simpa only [extendedBetti_nat] using hi

/-- At a fixed embedding dimension, one threshold in m works for every
interior degree at once. This spells out the divergence in Theorem 1.2. -/
theorem all_interior_betti_diverge (K : Type u) [Field K] (e : ℕ) (he : 8 ≤ e)
    (H : ∀ m : ℕ, 2 ≤ m → FamilyBettiInputs K m) :
    ∀ threshold : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ i : ℕ, 1 ≤ i → i ≤ e-2 →
        threshold < bettiNumber K (gluedGen m (e-8)) i := by
  intro threshold
  refine ⟨threshold + 4, ?_⟩
  intro m hm i hi he'
  have hm' : 2 ≤ m := by omega
  have hrow := (focused_theorem_1_2 K hm' (H m hm') (e-8)).2.2.2.2
  have := hrow i hi (by omega)
  omega

end Bresinsky
