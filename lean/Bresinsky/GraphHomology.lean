/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CycleQuotient
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Reduced zeroth homology of a simple graph

Sum the coefficients of a vertex chain separately on each connected
component. Its kernel is spanned by the oriented edge differences. On
cycles, this identifies the actual cycle quotient with the augmentation
kernel on components. Only the dimension calculation requires finiteness.
-/

@[expose] public section

noncomputable section

namespace Bresinsky.CycleQuot

universe u v w
variable (K : Type u) [Field K]
variable {M : Type v} [AddCommGroup M] [Module K M] (Z B : Submodule K M)
variable {N : Type w} [AddCommGroup N] [Module K N]

/-- The first isomorphism theorem for a surjection defined on cycles. -/
def equivOfSurjective (f : Z →ₗ[K] N) (hker : B.submoduleOf Z = LinearMap.ker f)
    (hs : Function.Surjective f) : CycleQuot K (V := M) Z B ≃ₗ[K] N :=
  (Submodule.quotEquivOfEq (B.submoduleOf Z) (LinearMap.ker f) hker).trans
    (LinearMap.quotKerEquivOfSurjective f hs)

end Bresinsky.CycleQuot

namespace Bresinsky.GraphHomology

universe u v w
variable (K : Type u) [Field K]

/-- Each vertex contributes its coefficient to the augmentation. -/
def augmentation (X : Type v) : (X →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun _ : X => (1 : K))

theorem augmentation_apply {X : Type v} (x : X →₀ K) :
    augmentation K X x = x.sum (fun _ a => a) := by
  simp [augmentation, Finsupp.linearCombination_apply, smul_eq_mul]

@[simp] theorem augmentation_single {X : Type v} (v : X) (a : K) :
    augmentation K X (Finsupp.single v a) = a := by
  simp [augmentation, Finsupp.linearCombination_single, smul_eq_mul]

def cycles (X : Type v) : Submodule K (X →₀ K) := LinearMap.ker (augmentation K X)

theorem mem_cycles_iff {X : Type v} (x : X →₀ K) :
    x ∈ cycles K X ↔ x.sum (fun _ a => a) = 0 := by
  change augmentation K X x = 0 ↔ _
  rw [augmentation_apply]

theorem augmentation_push {X : Type v} {Y : Type w} (f : X → Y) (x : X →₀ K) :
    augmentation K Y (Finsupp.lmapDomain K K f x) = augmentation K X x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a => simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, augmentation_single]

/-- Push coefficients forward along a function, preserving total mass zero. -/
def mapCycles {X : Type v} {Y : Type w} (f : X → Y) : cycles K X →ₗ[K] cycles K Y :=
  ((Finsupp.lmapDomain K K f).comp (cycles K X).subtype).codRestrict _ fun x =>
    (augmentation_push K f x.val).trans (show augmentation K X x.val = 0 from x.property)

variable {V : Type v} (G : SimpleGraph V)

def boundaries : Submodule K (V →₀ K) :=
  Submodule.span K {x | ∃ v w : V, G.Adj v w ∧
    x = Finsupp.single v (1 : K) - Finsupp.single w 1}

abbrev ReducedH0 := CycleQuot K (V := V →₀ K) (cycles K V) (boundaries K G)

/-- Sum all vertex coefficients in each component. -/
def componentMap : (V →₀ K) →ₗ[K] (G.ConnectedComponent →₀ K) :=
  Finsupp.lmapDomain K K G.connectedComponentMk

@[simp] theorem componentMap_single (v : V) (a : K) :
    componentMap K G (Finsupp.single v a) = Finsupp.single (G.connectedComponentMk v) a := by
  exact Finsupp.mapDomain_single

theorem edge_mem_boundaries {v w : V} (h : G.Adj v w) :
    Finsupp.single v (1 : K) - Finsupp.single w 1 ∈ boundaries K G :=
  Submodule.subset_span ⟨v, w, h, rfl⟩

/-- Telescoping edge differences along a walk gives its endpoint difference. -/
theorem reachable_sub_mem {v w : V} (h : G.Reachable v w) :
    Finsupp.single v (1 : K) - Finsupp.single w 1 ∈ boundaries K G := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | cons e p ih =>
    simpa only [sub_add_sub_cancel] using (boundaries K G).add_mem (edge_mem_boundaries K G e) ih

private def rep (c : G.ConnectedComponent) : V := c.nonempty_supp.choose

private theorem rep_spec (c : G.ConnectedComponent) : G.connectedComponentMk (rep G c) = c :=
  c.nonempty_supp.choose_spec

private def liftComponents : (G.ConnectedComponent →₀ K) →ₗ[K] (V →₀ K) :=
  Finsupp.lmapDomain K K (rep G)

private theorem lift_single (c : G.ConnectedComponent) (a : K) :
    liftComponents K G (Finsupp.single c a) = Finsupp.single (rep G c) a :=
  Finsupp.mapDomain_single

private theorem push_lift (x : G.ConnectedComponent →₀ K) :
    componentMap K G (liftComponents K G x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c a => rw [lift_single, componentMap_single, rep_spec]

private theorem sub_lift_push_mem (x : V →₀ K) :
    x - liftComponents K G (componentMap K G x) ∈ boundaries K G := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (boundaries K G).add_mem hx hy
  | single v a =>
    rw [componentMap_single, lift_single]
    have hpath : G.Reachable v (rep G (G.connectedComponentMk v)) :=
      SimpleGraph.ConnectedComponent.exact (G := G) (rep_spec G _).symm
    simpa only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one] using
      (boundaries K G).smul_mem a (reachable_sub_mem K G hpath)

/-- Edge differences generate precisely the chains whose mass on every
component vanishes. -/
theorem boundaries_eq_ker : boundaries K G = LinearMap.ker (componentMap K G) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, w, edge, rfl⟩
    change componentMap K G (Finsupp.single v 1 - Finsupp.single w 1) = 0
    rw [map_sub, componentMap_single, componentMap_single,
      SimpleGraph.ConnectedComponent.sound (G := G) edge.reachable, sub_self]
  · intro x hx
    have hz : componentMap K G x = 0 := hx
    simpa only [hz, map_zero, sub_zero] using sub_lift_push_mem K G x

theorem boundaries_le_cycles : boundaries K G ≤ cycles K V := by
  rw [boundaries_eq_ker]
  intro x hx
  change augmentation K V x = 0
  have hz : Finsupp.lmapDomain K K G.connectedComponentMk x = 0 := hx
  rw [← augmentation_push K G.connectedComponentMk x, hz, map_zero]

theorem ker_on_cycles :
    (boundaries K G).submoduleOf (cycles K V) = LinearMap.ker (mapCycles K G.connectedComponentMk) := by
  ext x
  change x.val ∈ boundaries K G ↔ mapCycles K G.connectedComponentMk x = 0
  rw [boundaries_eq_ker]
  change componentMap K G x.val = 0 ↔ mapCycles K G.connectedComponentMk x = 0
  exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun y : cycles K G.ConnectedComponent => y.val) h⟩

theorem onto_component_cycles : Function.Surjective (mapCycles K G.connectedComponentMk) := by
  intro x
  exact ⟨mapCycles K (rep G) x, Subtype.ext (push_lift K G x.val)⟩

/-- The class of a cycle corresponds to its augmentation-zero chain of
component sums. The forward map uses only the component projection. -/
def componentEquiv : ReducedH0 K G ≃ₗ[K] cycles K G.ConnectedComponent :=
  CycleQuot.equivOfSurjective K (M := V →₀ K) (N := ↥(cycles K G.ConnectedComponent))
    (cycles K V) (boundaries K G) (mapCycles K G.connectedComponentMk)
    (ker_on_cycles K G) (onto_component_cycles K G)

/-- For a nonempty finite vertex set the augmentation has rank one. For
the empty vertex set rank-nullity already forces its kernel to have rank zero. -/
theorem finrank_cycles (X : Type v) [Finite X] : Module.finrank K (cycles K X) = Nat.card X - 1 := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  have dim := (augmentation K X).finrank_range_add_finrank_ker
  rw [Module.finrank_finsupp_self] at dim
  rw [Nat.card_eq_fintype_card]
  change Module.finrank K (LinearMap.ker (augmentation K X)) = _
  by_cases h : Nonempty X
  · have onto : Function.Surjective (augmentation K X) := fun a =>
      ⟨Finsupp.single (Classical.choice h) a, augmentation_single K _ a⟩
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, CommSemiring.finrank_self] at dim
    omega
  · letI : IsEmpty X := ⟨fun x => h ⟨x⟩⟩
    have empty : Fintype.card X = 0 := Fintype.card_eq_zero
    omega

/-- Reduced H₀ of a finite simple graph has one fewer dimension than
there are connected components, with truncated subtraction for the empty graph. -/
theorem finrank_reducedH0 [Finite V] :
    Module.finrank K (ReducedH0 K G) = Nat.card G.ConnectedComponent - 1 :=
  (componentEquiv K G).finrank_eq.trans (finrank_cycles K G.ConnectedComponent)

end Bresinsky.GraphHomology
end
