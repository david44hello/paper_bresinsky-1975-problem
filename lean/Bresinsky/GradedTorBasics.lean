/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.TorRanks
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! # Comparing the actual Tor space with a resolution of the residue field -/

@[expose] public section

noncomputable section

namespace Bresinsky.GradedTorBasics

open CategoryTheory CategoryTheory.MonoidalCategory TorRanks

universe u

variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)
  (P : ProjectiveResolution (residueModule K e))

/-- Tensor the actual semigroup algebra with a resolution of the second Tor argument. -/
def tensorResolutionComplex : ChainComplex (ModuleCat.{u} (MvPolynomial (Fin e) K)) ℕ :=
  let R := MvPolynomial (Fin e) K
  let F := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R (SemigroupAlgebra K g))
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

/-- Resolution comparison for the polynomial-ring module underlying Tor. -/
def actualTorModuleIsoHomology (n : ℕ) :
    actualTorModule K g n ≅ (tensorResolutionComplex K g P).homology n :=
  P.isoLeftDerivedObj
    ((tensoringLeft (ModuleCat.{u} (MvPolynomial (Fin e) K))).obj
      (ModuleCat.of (MvPolynomial (Fin e) K) (SemigroupAlgebra K g))) n

/-- Over the coefficient field, the two adjacent differentials compute the same Tor space.
Degree projections on this short complex may be merely `K`-linear. -/
def actualTorSpaceIsoHomology (n : ℕ) :
    actualTorSpace K g n ≅ (((tensorResolutionComplex K g P).sc n).map
      (ModuleCat.restrictScalars (algebraMap K (MvPolynomial (Fin e) K)))).homology := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap K (MvPolynomial (Fin e) K))
  let S := (tensorResolutionComplex K g P).sc n
  change U.obj (actualTorModule K g n) ≅ (S.map U).homology
  exact U.mapIso (actualTorModuleIsoHomology K g P n) ≪≫ (S.mapHomologyIso U).symm

end Bresinsky.GradedTorBasics
