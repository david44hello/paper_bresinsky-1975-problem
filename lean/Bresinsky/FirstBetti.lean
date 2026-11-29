/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ComponentBudgetLower
public import Bresinsky.FiniteProjectorRanks
public import Bresinsky.WeightDecomposition
public import Bresinsky.FirstWeight
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Summing the first graded Betti ranks over the factorization fibers -/

public noncomputable section

namespace Bresinsky.FirstBetti

open ActualWeightSpace

universe u
variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)

/-- Once the first homogeneous ranks are computed from the components, the
finite sum is the attained presentation number. A full-support factorization
connects every fiber beyond the uniform cutoff. -/
theorem first_eq_of_weight_ranks (hg : ∀ i, 0 < g i)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (finiteWeight : ∀ h, Module.Finite K (actualWeightSpace K g 1 h))
    (rankWeight : ∀ h, Module.finrank K (actualWeightSpace K g 1 h) =
      Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1) :
    TorRanks.bettiNumber K g 1 = presentationNumber g := by
  obtain ⟨c, mem⟩ := hc
  let C := c + (∑ i, g i) + 1
  have connected (h : ℕ) (hh : C ≤ h) : (presentationFiberGraph g ∅ h).Preconnected := by
    dsimp only [C] at hh
    exact preconnected_of_full_support g (by omega) (full_support_of_large_degree g mem (by omega))
  let P := actualTorProjector K g 1
  have cutoff (h : ℕ) (hh : C ≤ h) : P h = 0 := by
    letI : Subsingleton (presentationFiberGraph g ∅ h).ConnectedComponent :=
      (connected h hh).subsingleton_connectedComponent
    have hz : Module.finrank K (actualWeightSpace K g 1 h) = 0 :=
      (rankWeight h).trans (Nat.sub_eq_zero_of_le (Finite.card_le_one_iff_subsingleton.mpr inferInstance))
    letI := finiteWeight h
    letI : Subsingleton ↥(P h).range := (Module.finrank_zero_iff
      (R := K) (M := ↥(actualWeightSpace K g 1 h))).mp hz
    exact LinearMap.ext fun x => congrArg Subtype.val
      (Subsingleton.elim ((P h).rangeRestrict x) (0 : (P h).range))
  have orth : Pairwise (fun h k => (P h).comp (P k) = 0) := by
    intro h k hne
    exact LinearMap.ext fun x => WeightDecomposition.projector_orthogonal K g 1 hne x
  have ranks := FiniteProjectorRanks.finite_and_finrank_eq_sum_range K P C orth
    (actualTorProjector_idempotent K g 1) (WeightDecomposition.exists_sum_projectors K g 1)
    cutoff finiteWeight
  calc
    _ = ∑ h ∈ Finset.range C, Module.finrank K (P h).range := ranks.2
    _ = ∑ h ∈ Finset.range C, (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1) :=
      Finset.sum_congr rfl fun h _ => rankWeight h
    _ = presentationNumber g :=
      (presentationNumber_eq_component_sum hg _ (fun h hd =>
        Finset.mem_range.mpr (lt_of_not_ge fun hh => hd (connected h hh)))).symm

private theorem empty_degree_components (hg : ∀ i, 0 < g i) :
    Nat.card (GeneratorGraph.graph g 0).ConnectedComponent - 1 =
      Nat.card (presentationFiberGraph g ∅ 0).ConnectedComponent - 1 := by
  letI : IsEmpty (GeneratorGraph.Vertex g 0) := ⟨fun i => by
    obtain ⟨s, _, he⟩ := i.property
    simp only [Finset.sum_singleton, Nat.cast_zero, zero_sub] at he
    have := hg i.val
    omega⟩
  have factorZero (x : FactorFiber g 0) : x.val = 0 := by
    funext i
    have hprod : x.val i * g i ≤ weightedDegree g x.val :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j * g j)) (Finset.mem_univ i)
    rw [x.property] at hprod
    exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp hprod)).resolve_right (hg i).ne'
  letI : Subsingleton (FactorFiber g 0) :=
    ⟨fun x y => Subtype.ext ((factorZero x).trans (factorZero y).symm)⟩
  have hsmall : Nat.card (presentationFiberGraph g ∅ 0).ConnectedComponent ≤ 1 := (Finite.card_le_one_iff_subsingleton.mpr inferInstance)
  rw [Nat.card_of_isEmpty, Nat.sub_eq_zero_of_le hsmall]

/-- For positive generators of a numerical semigroup, the actual first Tor
rank equals the minimum cardinality of a presentation of its degree kernel. -/
theorem first_eq_presentation (hg : ∀ i, 0 < g i)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    TorRanks.bettiNumber K g 1 = presentationNumber g := by
  apply first_eq_of_weight_ranks K g hg hc
  · intro h
    let E := (FirstWeight.actualWeightSpaceEquivReducedH0 K g h).trans
      (GraphHomology.componentEquiv K (GeneratorGraph.graph g h))
    let C := (GeneratorGraph.graph g h).ConnectedComponent
    letI : Fintype C := Fintype.ofFinite C
    let T := (GraphHomology.cycles K C).subtype.comp E.toLinearMap
    exact FiniteDimensional.of_injective T (Subtype.val_injective.comp E.injective)
  · intro h
    rw [FirstWeight.actualWeightSpace_finrank]
    cases h with
    | zero => exact empty_degree_components g hg
    | succ n =>
      exact congrArg (fun c : ℕ => c-1)
        (Nat.card_congr (GeneratorGraph.componentEquiv g (Nat.succ_pos n)).symm)

end Bresinsky.FirstBetti
