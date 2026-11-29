/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! # The two blocks of the odd-gluing differential

The even block receives multiplication by the old monomial of degree d.
The odd block receives the identity. A homotopy of the former gives an
explicit change of coordinates, and every cycle of the latter has a filling.
-/

@[expose] public section

namespace Bresinsky.GluingConeBlocks

variable {K A B C U : Type*} [Field K]
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable [AddCommGroup C] [Module K C] [AddCommGroup U] [Module K U]

def step (d : A →ₗ[K] B) (d' : B →ₗ[K] C) (μ : B →ₗ[K] B) : A × B →ₗ[K] B × C :=
  ((d.comp (LinearMap.fst K A B)) + μ.comp (LinearMap.snd K A B)).prod
    ((-d').comp (LinearMap.snd K A B))

@[simp] theorem step_apply (d : A →ₗ[K] B) (d' : B →ₗ[K] C) (μ : B →ₗ[K] B) (t : A × B) :
    step d d' μ t = (d t.1 + μ t.2, -d' t.2) := rfl

/-- New coordinate on the unprefixed old chain. Its inverse subtracts the same filling. -/
def shear (s : B →ₗ[K] A) : (A × B) ≃ₗ[K] (A × B) where
  toFun t := (t.1 + s t.2, t.2)
  invFun t := (t.1 - s t.2, t.2)
  left_inv t := by simp
  right_inv t := by simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  map_smul' c a := by simp [smul_add]

/-- If multiplication is null-homotopic then the cone has the direct-sum
differential, with a negative sign on the shifted factor. -/
theorem shear_step (d : A →ₗ[K] B) (d' : B →ₗ[K] C) (μ : B →ₗ[K] B)
    (s : B →ₗ[K] A) (s' : C →ₗ[K] B) (hs : ∀ b, d (s b) + s' (d' b) = μ b) (t : A × B) :
    shear s' (step d d' μ t) = step d d' 0 (shear s t) := by
  apply Prod.ext
  · change (d t.1 + μ t.2) + s' (-d' t.2) = d (t.1 + s t.2) + 0
    rw [← hs t.2, map_neg, map_add, add_zero]
    abel
  · rfl

/-- In the identity block a cycle (a,b) has filling (0,a). -/
theorem identity_fill (up : U →ₗ[K] A) (d : A →ₗ[K] B) (d' : B →ₗ[K] C)
    (t : A × B) (ht : step d d' LinearMap.id t = 0) :
    step up d LinearMap.id (0, t.1) = t := by
  have he : d t.1 + t.2 = 0 := congrArg Prod.fst ht
  apply Prod.ext
  · simp
  · change -d t.1 = t.2
    calc
      -d t.1 = -d t.1 + (d t.1 + t.2) := by rw [he, add_zero]
      _ = t.2 := by abel

/-- Reorder the four coordinates provided by the parity and word
decompositions. The two cross-terms give the monomial and identity blocks. -/
def separate : ((A × A) × (B × B)) ≃ₗ[K] ((A × B) × (A × B)) where
  toFun t := ((t.1.1, t.2.2), (t.1.2, t.2.1))
  invFun t := ((t.1.1, t.2.1), (t.2.2, t.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem separate_step (d : A →ₗ[K] B) (d' : B →ₗ[K] C) (μ : B →ₗ[K] B)
    (a b : A) (c t : B) :
    separate (K := K) ((d a + μ t, d b + c), (-d' c, -d' t)) =
      (step d d' μ (a, t), step d d' LinearMap.id (b, c)) := rfl

end Bresinsky.GluingConeBlocks
