/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ActualWeightSpace
public import Bresinsky.DivisorWeightChains
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Divisor ranks in actual Tor weight spaces

The three weight terms in lengths j+3, j+2, j+1 have divisor chain
degrees j+2, j+1, j. Their two differential squares identify both the
cycle kernel and the incoming boundary range. Passing to the quotient
therefore computes the homology of the specified weight subcomplex.

The term comparison uses `ActualWeightSpace.weightCoordinates_d` and
`DivisorWeightChains.forget_boundary`. The final transport into actual
Tor uses `ActualWeightSpace.actualWeightSpaceEquiv`.
-/

public noncomputable section

namespace Bresinsky.GradedDivisorRanks

open CategoryTheory

universe u
variable (K : Type u) [Field K]

section Modules

variable {V : Type u} [AddCommGroup V] [Module K V]

/-- Transport the denominator while the submodules and their ambient types
are still variables. The target uses the same quotient wrapper as divisor homology. -/
private def quotientEquiv {X : Type u} [AddCommGroup X] [Module K X]
    (P : Submodule K X) (Z B : Submodule K V) (e : X ≃ₗ[K] Z)
    (h : P.map e.toLinearMap = B.submoduleOf Z) :
    (X ⧸ P) ≃ₗ[K] CycleQuot K Z B := by
  change (X ⧸ P) ≃ₗ[K] (↥Z ⧸ B.submoduleOf Z)
  exact Submodule.Quotient.equiv P (B.submoduleOf Z) e h

/-- Compute short-complex homology using three term equivalences with
submodules of one ambient module and two commuting differential squares. -/
private def homologyFromCoordinates (S : ShortComplex (ModuleCat.{u} K))
    (P C N : Submodule K V) (d : V →ₗ[K] V)
    (upper : S.X₁ ≃ₗ[K] P) (middle : S.X₂ ≃ₗ[K] C) (lower : S.X₃ ≃ₗ[K] N)
    (incoming : ∀ x : S.X₁, (middle (S.f x)).val = d (upper x).val)
    (outgoing : ∀ x : S.X₂, (lower (S.g x)).val = d (middle x).val) :
    S.homology ≃ₗ[K] CycleQuot K (C ⊓ LinearMap.ker d) (P.map d) := by
  let Z : Submodule K V := C ⊓ LinearMap.ker d
  have closed (x : LinearMap.ker S.g.hom) : d (middle x.val).val = 0 := by
    have hx : S.g x.val = 0 := x.property
    rw [← outgoing x.val, hx, map_zero] <;> rfl
  let f : LinearMap.ker S.g.hom →ₗ[K] Z :=
    (C.subtype.comp (middle.toLinearMap.comp (LinearMap.ker S.g.hom).subtype)).codRestrict Z
      (fun x => ⟨(middle x.val).property, closed x⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have hv : (middle x.val).val = (middle y.val).val := congrArg (fun z : Z => z.val) he
      exact Subtype.ext (middle.injective (Subtype.ext hv))
    · intro z
      let c : C := ⟨z.val, z.property.1⟩
      let x := middle.symm c
      have hx : middle x = c := middle.apply_symm_apply c
      have hg : S.g x = 0 := by
        apply lower.injective
        rw [map_zero]
        apply Subtype.ext
        change (lower (S.g x)).val = 0
        rw [outgoing, hx]
        exact z.property.2
      refine ⟨⟨x, hg⟩, Subtype.ext ?_⟩
      change (middle x).val = z.val
      exact congrArg (fun t : C => t.val) hx
  let e : LinearMap.ker S.g.hom ≃ₗ[K] Z := LinearEquiv.ofBijective f hf
  have hB : S.moduleCatToCycles.range.map e.toLinearMap = (P.map d).submoduleOf Z := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      change (middle (S.f x)).val ∈ P.map d
      exact ⟨(upper x).val, (upper x).property, (incoming x).symm⟩
    · intro hz
      change z.val ∈ P.map d at hz
      obtain ⟨p, hp, he⟩ := hz
      obtain ⟨x, hx⟩ := upper.surjective (⟨p, hp⟩ : P)
      refine ⟨S.moduleCatToCycles x, ⟨x, rfl⟩, Subtype.ext ?_⟩
      change (middle (S.f x)).val = z.val
      rw [incoming, hx]
      exact he
  exact S.moduleCatHomologyIso.toLinearEquiv.trans
    (quotientEquiv K S.moduleCatToCycles.range Z (P.map d) e hB)

end Modules

private abbrev W (m h : ℕ) := ActualWeightSpace.weightComplex K (gen m) h

private def termEquiv (m h n : ℕ) :
    (W K m h).X (n+1) ≃ₗ[K] DivisorHomology.chains K m h n :=
  (ActualWeightSpace.weightCoordinates K (gen m) (n+1) h).trans
    (DivisorWeightChains.chainEquiv K m h n)

set_option maxRecDepth 8192 in
private theorem termEquiv_d (m h n : ℕ) (x : (W K m h).X ((n+1)+1)) :
    (termEquiv K m h n ((W K m h).d ((n+1)+1) (n+1) x)).val =
      Homology.boundary K (termEquiv K m h (n+1) x).val := by
  let y := ActualWeightSpace.weightCoordinates K (gen m) ((n+1)+1) h x
  calc
    _ = DivisorWeightChains.forget K m
        (ActualWeightSpace.weightCoordinates K (gen m) (n+1) h
          ((W K m h).d ((n+1)+1) (n+1) x)).val :=
      DivisorWeightChains.chainEquiv_val K m h n _
    _ = DivisorWeightChains.forget K m (WeightProjection.boundary K (gen m) y.val) :=
      congrArg (DivisorWeightChains.forget K m)
        (ActualWeightSpace.weightCoordinates_d K (gen m) (n+1) h x)
    _ = Homology.boundary K (DivisorWeightChains.forget K m y.val) :=
      LinearMap.congr_fun (DivisorWeightChains.forget_boundary K m) y.val
    _ = _ := congrArg (Homology.boundary K) (DivisorWeightChains.chainEquiv_val K m h (n+1) y).symm

set_option maxRecDepth 8192 in
/-- Homology of the actual weight subcomplex in length j+2, in the divisor
cycle and boundary quotient in degree j+1. -/
def weightHomologyEquivDivisor (m h j : ℕ) :
    (ActualWeightSpace.weightComplex K (gen m) h).homology (j+2) ≃ₗ[K]
      DivisorHomology.ReducedDivisorHomology K m h (j+1) := by
  let W' := W K m h
  let n := j+1
  let S := W'.sc' ((n+1)+1) (n+1) n
  have hi : (ComplexShape.down ℕ).prev (n+1) = (n+1)+1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel ((n+1)+1) (n+1) from rfl)
  have hk : (ComplexShape.down ℕ).next (n+1) = n :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)
  let i : W'.homology (n+1) ≅ S.homology := W'.homologyIsoSc' ((n+1)+1) (n+1) n hi hk
  exact i.toLinearEquiv.trans (homologyFromCoordinates K S
    (DivisorHomology.chains K m h (n+1)) (DivisorHomology.chains K m h n)
    (DivisorHomology.chains K m h j) (Homology.boundary K)
    (termEquiv K m h (n+1)) (termEquiv K m h n) (termEquiv K m h j)
    (termEquiv_d K m h n) (termEquiv_d K m h j))

/-- The weight-h subspace inside actual Tor, identified with reduced divisor homology. -/
def actualWeightSpaceEquivDivisor (m h j : ℕ) :
    ActualWeightSpace.actualWeightSpace K (gen m) (j+2) h ≃ₗ[K]
      DivisorHomology.ReducedDivisorHomology K m h (j+1) :=
  (ActualWeightSpace.actualWeightSpaceEquiv K (gen m) (j+2) h).trans
    (weightHomologyEquivDivisor K m h j)

theorem y1_finrank (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    Module.finrank K (ActualWeightSpace.actualWeightSpace K (gen m) 2 (Fibers.y1 m k)) = 1 :=
  (actualWeightSpaceEquivDivisor K m (Fibers.y1 m k) 0).finrank_eq.trans
    (DivisorHomology.y1_finrank K m k hm hk hkm)

theorem y2_finrank (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) :
    Module.finrank K (ActualWeightSpace.actualWeightSpace K (gen m) 3 (Fibers.y2 m k)) = 1 :=
  (actualWeightSpaceEquivDivisor K m (Fibers.y2 m k) 1).finrank_eq.trans
    (DivisorHomology.y2_finrank K m k hm hk hkm)

end Bresinsky.GradedDivisorRanks
