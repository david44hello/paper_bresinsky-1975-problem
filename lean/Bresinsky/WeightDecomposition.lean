/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ActualWeightSpace
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! # Finite weight decomposition of individual Tor classes

A cycle in the restricted tensor complex has finitely supported monomial-word
coordinates. Projecting those coordinates preserves cycles. The quotient map
to homology and the Koszul comparison send this decomposition to actual Tor.
-/

@[expose] public noncomputable section

set_option maxRecDepth 8192

namespace Bresinsky.WeightDecomposition

open CategoryTheory ActualWeightSpace

universe u

variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)

/-- Coordinates of the underlying tensor chain of a cycle. -/
private def cycleCoordinates (n : ℕ) :
    (restrictedComplex K g).cycles n →ₗ[K] WeightProjection.Chains K g :=
  (expand K g n).comp ((restrictedComplex K g).iCycles n).hom

private theorem cycleCoordinates_injective (n : ℕ) : Function.Injective (cycleCoordinates K g n) :=
  (expand_injective K g n).comp
    ((ModuleCat.mono_iff_injective ((restrictedComplex K g).iCycles n)).mp inferInstance)

private abbrev cycleProjector (n h : ℕ) :=
  (HomologicalComplex.cyclesMap (chainProjector K g h) n).hom

private theorem cycleCoordinates_projector (n h : ℕ) (z : (restrictedComplex K g).cycles n) :
    cycleCoordinates K g n (cycleProjector K g n h z) =
      WeightProjection.project K g h (cycleCoordinates K g n z) := by
  have square := congrArg
    (fun f : (restrictedComplex K g).cycles n ⟶ (restrictedComplex K g).X n => f.hom z)
    (HomologicalComplex.cyclesMap_i (chainProjector K g h) n)
  have hi : ((restrictedComplex K g).iCycles n).hom (cycleProjector K g n h z) =
      termProjector K g n h (((restrictedComplex K g).iCycles n).hom z) := by
    simpa only [cycleProjector, ModuleCat.hom_comp, LinearMap.comp_apply, chainProjector_f_hom]
      using square
  exact (congrArg (expand K g n) hi).trans
    (expand_termProjector K g n h (((restrictedComplex K g).iCycles n).hom z))

/-- Take the homology class of a representative and transport it back to Tor. -/
private def torClass (n : ℕ) : (restrictedComplex K g).cycles n →ₗ[K] TorRanks.actualTorSpace K g n :=
  ((restrictedComplex K g).homologyπ n ≫ (comparison K g n).inv).hom

private theorem torClass_surjective (n : ℕ) : Function.Surjective (torClass K g n) :=
  (ModuleCat.epi_iff_surjective ((restrictedComplex K g).homologyπ n ≫
    (comparison K g n).inv)).mp inferInstance

private theorem projector_torClass (n h : ℕ) (z : (restrictedComplex K g).cycles n) :
    actualTorProjector K g n h (torClass K g n z) = torClass K g n (cycleProjector K g n h z) := by
  let E := comparison K g n
  let p := chainProjector K g h
  have comm : ((restrictedComplex K g).homologyπ n ≫ E.inv) ≫
      (E.hom ≫ HomologicalComplex.homologyMap p n ≫ E.inv) =
      HomologicalComplex.cyclesMap p n ≫ ((restrictedComplex K g).homologyπ n ≫ E.inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.homologyπ_naturality_assoc]
  exact congrArg (fun f : (restrictedComplex K g).cycles n ⟶ TorRanks.actualTorSpace K g n =>
    f.hom z) comm

/-- Projecting first to k and then to a distinct weight h kills every Tor class. -/
theorem projector_orthogonal (n : ℕ) {h k : ℕ} (hne : h ≠ k)
    (x : TorRanks.actualTorSpace K g n) :
    actualTorProjector K g n h (actualTorProjector K g n k x) = 0 := by
  obtain ⟨z, rfl⟩ := torClass_surjective K g n x
  have hz : cycleProjector K g n h (cycleProjector K g n k z) = 0 := by
    apply cycleCoordinates_injective K g n
    simp only [cycleCoordinates_projector, map_zero]
    exact WeightProjection.project_disjoint K g hne (cycleCoordinates K g n z)
  simp only [projector_torClass, hz, map_zero]

/-- Each class is the sum of its projections at the weights of any chosen representative. -/
theorem exists_sum_projectors (n : ℕ) :
    ∀ x : TorRanks.actualTorSpace K g n, ∃ s : Finset ℕ,
      ∑ h ∈ s, actualTorProjector K g n h x = x := by
  classical
  intro x
  obtain ⟨z, rfl⟩ := torClass_surjective K g n x
  let s := (cycleCoordinates K g n z).support.image (WeightProjection.weight g)
  refine ⟨s, ?_⟩
  have hz : ∑ h ∈ s, cycleProjector K g n h z = z := by
    apply cycleCoordinates_injective K g n
    simp only [map_sum, cycleCoordinates_projector]
    exact WeightProjection.sum_project K g (cycleCoordinates K g n z)
  simpa only [projector_torClass, map_sum] using congrArg (torClass K g n) hz

end Bresinsky.WeightDecomposition
