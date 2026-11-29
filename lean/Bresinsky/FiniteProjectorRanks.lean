/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The total rank of a finite family of weight summands

The finite reconstruction set may depend on the vector. Below the cutoff,
the coordinates are the projections themselves, and the inverse sums the
inclusions of their ranges.
-/

public noncomputable section

namespace Bresinsky.FiniteProjectorRanks

universe u v

variable (K : Type u) [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable (P : ℕ → V →ₗ[K] V) (C : ℕ)
variable (orth : Pairwise (fun h k => (P h).comp (P k) = 0))
variable (idem : ∀ h, (P h).comp (P h) = P h)
variable (decomp : ∀ x : V, ∃ s : Finset ℕ, (∑ h ∈ s, P h x) = x)
variable (cutoff : ∀ h, C ≤ h → P h = 0)

include orth idem decomp cutoff

/-- Coordinates in the ranges of the projectors of weights strictly below C. -/
@[expose] def equivPiRange : V ≃ₗ[K] ((i : Fin C) → (P i.val).range) := by
  classical
  let coords : V →ₗ[K] ((i : Fin C) → (P i.val).range) :=
    LinearMap.pi fun i : Fin C => (P i.val).rangeRestrict
  have injective : Function.Injective coords := by
    intro x y hxy
    have same (h : ℕ) : P h x = P h y := by
      by_cases hc : h < C
      · exact congrArg (fun z : (P h).range => z.val) (congrFun hxy (⟨h, hc⟩ : Fin C))
      · simp [cutoff h (Nat.le_of_not_gt hc)]
    obtain ⟨s, hs⟩ := decomp (x - y)
    apply sub_eq_zero.mp
    calc
      x - y = ∑ h ∈ s, P h (x - y) := hs.symm
      _ = 0 := Finset.sum_eq_zero fun h _ => by rw [map_sub, same h, sub_self]
  have recover (y : (i : Fin C) → (P i.val).range) :
      coords (∑ j : Fin C, (y j).val) = y := by
    funext i
    apply Subtype.ext
    change P i.val (∑ j : Fin C, (y j).val) = (y i).val
    rw [map_sum]
    calc
      (∑ j : Fin C, P i.val (y j).val) = P i.val (y i).val := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        intro j _ hji
        have hij : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
        obtain ⟨z, hz⟩ := (y j).property
        rw [← hz]
        exact LinearMap.congr_fun (orth hij) z
      _ = (y i).val := by
        obtain ⟨z, hz⟩ := (y i).property
        rw [← hz]
        exact LinearMap.congr_fun (idem i.val) z
  exact {
    __ := coords
    invFun := fun y => ∑ i : Fin C, (y i).val
    left_inv := fun x => injective (recover (coords x))
    right_inv := recover }

@[simp] theorem equivPiRange_apply_val (x : V) (i : Fin C) :
    (equivPiRange K P C orth idem decomp cutoff x i).val = P i.val x := rfl

@[simp] theorem equivPiRange_symm_apply (y : (i : Fin C) → (P i.val).range) :
    (equivPiRange K P C orth idem decomp cutoff).symm y = ∑ i : Fin C, (y i).val := rfl

/-- Finiteness of the summands gives a finite total space, and their
finranks add with each weight in `Finset.range C` counted once. -/
theorem finite_and_finrank_eq_sum_range (finiteRange : ∀ h, Module.Finite K (P h).range) :
    Module.Finite K V ∧ Module.finrank K V = ∑ h ∈ Finset.range C, Module.finrank K (P h).range := by
  letI : ∀ i : Fin C, Module.Finite K (P i.val).range := fun i => finiteRange i.val
  let e := equivPiRange K P C orth idem decomp cutoff
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, ?_⟩
  calc
    Module.finrank K V = Module.finrank K ((i : Fin C) → (P i.val).range) := e.finrank_eq
    _ = ∑ i : Fin C, Module.finrank K (P i.val).range :=
      Module.finrank_pi_fintype K (M := fun i : Fin C => ↥((P i.val).range))
    _ = ∑ h ∈ Finset.range C, Module.finrank K (P h).range :=
      (Finset.sum_range (n := C) (fun h => Module.finrank K (P h).range)).symm

end Bresinsky.FiniteProjectorRanks
