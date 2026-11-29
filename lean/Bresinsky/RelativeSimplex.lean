/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CycleQuotient
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The connecting isomorphism for an exact ambient simplex

A relative cycle is represented by a chain whose boundary lies in the
subcomplex. Its ordinary boundary determines a class in the subcomplex one
degree lower. Exactness of the full simplex in the two middle terms makes
this map an isomorphism.
-/

public noncomputable section

namespace Bresinsky.RelativeSimplex

variable {K U V W X : Type*} [Field K]
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- At consecutive full-simplex terms U → V → W → X, let A and B be
the subcomplex terms inside V and W. Quotienting relative cycles in V
by full boundaries and by A computes the ordinary subcomplex homology in W. -/
def connectingEquiv (f : U →ₗ[K] V) (g : V →ₗ[K] W) (k : W →ₗ[K] X)
    (A : Submodule K V) (B : Submodule K W) (hV : f.range = g.ker) (hW : g.range = k.ker) :
    CycleQuot K (B.comap g) (f.range ⊔ A) ≃ₗ[K] CycleQuot K (B ⊓ k.ker) (A.map g) := by
  let Z := B.comap g
  let H := B ⊓ k.ker
  let b := A.map g
  let T : Z →ₗ[K] H := (g.comp Z.subtype).codRestrict H (fun z =>
    ⟨z.property, hW ▸ (show g z.val ∈ g.range from ⟨z.val, rfl⟩)⟩)
  let q := (CycleQuot.classOf K H b).comp T
  have onto : Function.Surjective q := by
    have ontoClass : Function.Surjective (CycleQuot.classOf K H b) := (b.submoduleOf H).mkQ_surjective
    intro y
    obtain ⟨z, rfl⟩ := ontoClass y
    have hz : z.val ∈ g.range := hW.symm ▸ z.property.2
    obtain ⟨v, hv⟩ := hz
    have hvZ : v ∈ Z := by
      change g v ∈ B
      rw [hv]
      exact z.property.1
    refine ⟨⟨v, hvZ⟩, congrArg (CycleQuot.classOf K H b) (Subtype.ext hv)⟩
  have kerEq : (f.range ⊔ A).submoduleOf Z = q.ker := by
    ext z
    change z.val ∈ f.range ⊔ A ↔ CycleQuot.classOf K H b (T z) = 0
    rw [CycleQuot.classOf_eq_zero]
    change z.val ∈ f.range ⊔ A ↔ g z.val ∈ A.map g
    constructor
    · intro hz
      obtain ⟨x, hx, a, ha, hsum⟩ := Submodule.mem_sup.mp hz
      have hx0 : g x = 0 := by
        change x ∈ g.ker
        rwa [← hV]
      exact ⟨a, ha, by rw [← hsum, map_add, hx0, zero_add]⟩
    · rintro ⟨a, ha, he⟩
      have hx : z.val-a ∈ g.ker := by
        change g (z.val-a) = 0
        rw [map_sub, he, sub_self]
      exact Submodule.mem_sup.mpr ⟨z.val-a, hV.symm ▸ hx, a, ha, sub_add_cancel ..⟩
  change (↥Z ⧸ (f.range ⊔ A).submoduleOf Z) ≃ₗ[K] _
  exact (Submodule.quotEquivOfEq _ _ kerEq).trans (LinearMap.quotKerEquivOfSurjective q onto)

end Bresinsky.RelativeSimplex
