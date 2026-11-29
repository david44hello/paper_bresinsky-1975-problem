/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Cycles modulo boundaries

For submodules `Z` and `B` of a common ambient module, the denominator in
`Z` is the preimage of `B` under the inclusion of `Z`. When `B ≤ Z`, this
is the usual quotient of cycles by boundaries.
-/

public section

namespace Bresinsky

noncomputable section

universe u v

set_option maxHeartbeats 50000

/-- The submodule quotient in the cycle carrier. -/
@[expose] def CycleQuot (K : Type u) [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (Z B : Submodule K V) : Type v := ↥Z ⧸ B.submoduleOf Z

namespace CycleQuot

variable (K : Type u) [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable (Z B : Submodule K V)

@[expose] instance instAddCommGroup : AddCommGroup (CycleQuot K Z B) :=
  inferInstanceAs (AddCommGroup (↥Z ⧸ B.submoduleOf Z))

@[expose] instance instModule : Module K (CycleQuot K Z B) :=
  inferInstanceAs (Module K (↥Z ⧸ B.submoduleOf Z))

/-- Send a cycle to its class. -/
@[expose] def classOf : ↥Z →ₗ[K] CycleQuot K Z B :=
  (B.submoduleOf Z).mkQ

theorem classOf_eq_zero (z : Z) : classOf K Z B z = 0 ↔ z.val ∈ B := by
  change (Submodule.Quotient.mk z : ↥Z ⧸ B.submoduleOf Z) = 0 ↔ z.val ∈ B
  exact Submodule.Quotient.mk_eq_zero (B.submoduleOf Z) (x := z)

/-- A functional vanishing on boundaries detects a class on which it takes value one. -/
theorem class_ne_zero (w : V →ₗ[K] K) (hw : B ≤ LinearMap.ker w)
    (z : Z) (hz : w z.val = 1) : classOf K Z B z ≠ 0 := by
  intro h
  have hzero : w z.val = 0 := hw ((classOf_eq_zero K Z B z).mp h)
  exact one_ne_zero (hz.symm.trans hzero)

/-- The detector identifies the quotient with the field when every cycle differs
from its detected multiple of `z` by a boundary. -/
def equivOfDetector (w : V →ₗ[K] K) (hw : B ≤ LinearMap.ker w)
    (z : Z) (hz : w z.val = 1) (reduce : ∀ x : Z, x.val - w x.val • z.val ∈ B) :
    CycleQuot K Z B ≃ₗ[K] K := by
  let f : ↥Z →ₗ[K] K := w.comp Z.subtype
  have hker : B.submoduleOf Z = LinearMap.ker f := by
    apply le_antisymm
    · intro x hx
      exact hw (show x.val ∈ B from hx)
    · intro x hx
      have hx₀ : w x.val = 0 := hx
      change x.val ∈ B
      simpa only [hx₀, zero_smul, sub_zero] using reduce x
  have hsurj : Function.Surjective f := by
    intro a
    refine ⟨a • z, ?_⟩
    change w (a • z.val) = a
    simp [hz, smul_eq_mul]
  change (↥Z ⧸ B.submoduleOf Z) ≃ₗ[K] K
  exact (Submodule.quotEquivOfEq (B.submoduleOf Z) (LinearMap.ker f) hker).trans
    (LinearMap.quotKerEquivOfSurjective f hsurj)

-- Smoke check of both public conclusions with the wrapper's inferred instances.
example (w : V →ₗ[K] K) (hw : B ≤ LinearMap.ker w)
    (z : Z) (hz : w z.val = 1) (h : ∀ x : Z, x.val - w x.val • z.val ∈ B) :
    classOf K Z B z ≠ 0 ∧ Nonempty (CycleQuot K Z B ≃ₗ[K] K) :=
  ⟨class_ne_zero K Z B w hw z hz, ⟨equivOfDetector K Z B w hw z hz h⟩⟩

end CycleQuot

end

end Bresinsky
