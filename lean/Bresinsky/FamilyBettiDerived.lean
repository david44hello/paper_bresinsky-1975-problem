/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FamilyBetti
public import Bresinsky.FiveSymmetric
public import Bresinsky.FirstBetti
public import Bresinsky.DivisorMultiplicity
public import Bresinsky.ZerothBetti

/-! # Betti bounds with the computed base multiplicities and first ranks -/

public section

namespace Bresinsky

open TorRanks (bettiNumber)

universe u
variable (K : Type u) [Field K]

/-- Supply the classical-input structure for the original theorem from
base duality and the gluing step. The lower bounds in degrees two and
three use the homogeneous pieces of the actual Koszul tensor complex. -/
theorem familyBettiInputs_of_duality_gluing {m : ℕ} (hm : 2 ≤ m)
    (dual : SymmetricAt (H8 m) (cubeF m) → ∀ i : ℕ, i < 8 →
      bettiNumber K (gen m) i = bettiNumber K (gen m) (7-i))
    (glue : SingleGluingBettiInput K m) : FamilyBettiInputs K m where
  hZero := ZerothBetti.bettiNumber_zero_H8 K hm
  hFirst := FirstBetti.first_eq_presentation K (gen m)
    (fun i => (gen_window hm i).1.trans_le (gen_window hm i).2.1)
    (hasConductor_of_finite_complement (cube_cofinite m))
  hTail := DivisorMultiplicity.betti_tail K m
  hDual := dual
  hBH1 := DivisorMultiplicity.multiplicity K m 0
  hBH2 := DivisorMultiplicity.multiplicity K m 1
  hGS := glue

/-- A symmetric five-generated numerical semigroup has the stated Betti
vector assuming self-duality and the positive-codimension Euler identity. -/
theorem five_betti_of_duality_euler {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hs : SymmetricAt S F)
    (dual : SymmetricAt S F → ∀ i : ℕ, i < 5 → bettiNumber K g i = bettiNumber K g (4-i))
    (euler : (∑ i ∈ Finset.range 5, (-1 : ℤ)^i * (bettiNumber K g i : ℤ)) = 0) :
    bettiNumber K g 0 = 1 ∧ bettiNumber K g 1 = presentationNumber g ∧
    bettiNumber K g 2 = 2 * presentationNumber g - 2 ∧ bettiNumber K g 3 = presentationNumber g ∧
    bettiNumber K g 4 = 1 ∧ bettiNumber K g 1 ≤ 60 ∧ bettiNumber K g 3 ≤ 60 ∧
    bettiNumber K g 2 ≤ 118 := by
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := by
    rw [hg.generates]
    exact hasConductor_of_finite_complement hg.finite_complement
  exact focused_theorem_1_5_betti K hg hs (ZerothBetti.bettiNumber_zero K g hg.positive)
    (FirstBetti.first_eq_presentation K g hg.positive hc) dual euler

end Bresinsky
