/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! # The finite Euler sum of a chain complex of vector spaces -/

public noncomputable section

namespace Bresinsky.HomologyEuler

open CategoryTheory

universe u v
variable {K : Type u} [Field K]

/-- The middle term has the dimensions of homology and of both adjacent images. -/
theorem shortComplex_finrank (S : ShortComplex (ModuleCat.{v} K)) [Module.Finite K S.X₂] :
    Module.finrank K S.X₂ = Module.finrank K S.homology +
      Module.finrank K S.g.hom.range + Module.finrank K S.f.hom.range := by
  have hle : S.f.hom.range ≤ S.g.hom.ker := by
    rintro _ ⟨x, rfl⟩
    exact S.moduleCat_zero_apply x
  have hrestrict : S.moduleCatToCycles.range = S.f.hom.range.submoduleOf S.g.hom.ker :=
    LinearMap.range_codRestrict S.g.hom.ker S.f.hom S.moduleCat_zero_apply
  have hboundaries : Module.finrank K S.moduleCatToCycles.range = Module.finrank K S.f.hom.range := by
    rw [hrestrict]
    exact (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have hquot : Module.finrank K S.homology =
      Module.finrank K (↥S.g.hom.ker ⧸ S.moduleCatToCycles.range) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have hcycles : Module.finrank K S.homology + Module.finrank K S.f.hom.range =
      Module.finrank K S.g.hom.ker := by
    rw [hquot, ← hboundaries]
    exact Submodule.finrank_quotient_add_finrank _
  have hrank := S.g.hom.finrank_range_add_finrank_ker
  omega

variable (C : ChainComplex (ModuleCat.{v} K) ℕ) [∀ n : ℕ, Module.Finite K (C.X n)]

/-- In degree zero the displayed outgoing differential is `C.d 0 0`,
which vanishes by the shape of a natural-number chain complex. -/
theorem finrank_term (n : ℕ) :
    Module.finrank K (C.X n) = Module.finrank K (C.homology n) +
      Module.finrank K (C.d n (n - 1)).hom.range + Module.finrank K (C.d (n + 1) n).hom.range := by
  have hn : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ k =>
      change (ComplexShape.down ℕ).next (k + 1) = (k + 1) - 1
      rw [ChainComplex.next_nat_succ, Nat.add_sub_cancel]
  let S := C.sc' (n + 1) n (n - 1)
  letI : Module.Finite K S.X₂ := (inferInstance : Module.Finite K (C.X n))
  have hh : Module.finrank K (C.homology n) = Module.finrank K S.homology :=
    (C.homologyIsoSc' (n + 1) n (n - 1) (ChainComplex.prev ℕ n) hn).toLinearEquiv.finrank_eq
  rw [hh]
  exact shortComplex_finrank S

private theorem telescope (X H B : ℕ → ℤ) (hzero : B 0 = 0)
    (hterm : ∀ n, X n = H n + B n + B (n + 1)) (e : ℕ) :
    (∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * X n) =
      (∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * H n) + (-1 : ℤ) ^ e * B (e + 1) := by
  induction e with
  | zero =>
    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, hzero, add_zero] using hterm 0
  | succ e ih =>
    rw [Finset.sum_range_succ (fun n ↦ (-1 : ℤ) ^ n * X n) (e + 1),
      Finset.sum_range_succ (fun n ↦ (-1 : ℤ) ^ n * H n) (e + 1), ih, hterm (e + 1),
      pow_succ (-1 : ℤ) e]
    ring

private theorem image_finrank_of_zero {V W : ModuleCat.{v} K} {f : V ⟶ W} (hf : f = 0) :
    (Module.finrank K f.hom.range : ℤ) = 0 := by
  subst f
  have hr : LinearMap.range (0 : V →ₗ[K] W) = ⊥ := LinearMap.range_zero
  have hz : Module.finrank K (LinearMap.range (0 : V →ₗ[K] W)) = 0 :=
    (congrArg (fun P : Submodule K W ↦ Module.finrank K P) hr).trans (finrank_bot K W)
  exact congrArg (fun r : ℕ ↦ (r : ℤ)) hz

/-- Before imposing the top boundary condition, the signed rank of its
incoming differential is the exact correction to the homology sum. -/
theorem alternating_finrank_X_eq_homology_add_boundary (e : ℕ) :
    (∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * (Module.finrank K (C.X n) : ℤ)) =
      (∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * (Module.finrank K (C.homology n) : ℤ)) +
        (-1 : ℤ) ^ e * (Module.finrank K (C.d (e + 1) e).hom.range : ℤ) := by
  let B (n : ℕ) : ℤ := Module.finrank K (C.d n (n - 1)).hom.range
  have hd₀ : C.d 0 0 = 0 := C.shape 0 0 (by change ¬ (0 + 1 = (0 : ℕ)); decide)
  have hzero : B 0 = 0 := image_finrank_of_zero hd₀
  have hsucc (n : ℕ) : B (n + 1) = (Module.finrank K (C.d (n + 1) n).hom.range : ℤ) :=
    congrArg (fun j : ℕ ↦ (Module.finrank K (C.d (n + 1) j).hom.range : ℤ))
      (Nat.add_sub_cancel n 1)
  have hterm (n : ℕ) : (Module.finrank K (C.X n) : ℤ) =
      (Module.finrank K (C.homology n) : ℤ) + B n + B (n + 1) := by
    rw [hsucc n]
    simpa only [Nat.cast_add] using
      congrArg (fun r : ℕ ↦ (r : ℤ)) (finrank_term C n)
  simpa only [hsucc e] using telescope
    (fun n ↦ (Module.finrank K (C.X n) : ℤ)) (fun n ↦ (Module.finrank K (C.homology n) : ℤ))
    B hzero hterm e

/-- Equality of the signed sums over degrees zero through `e`, inclusive. -/
theorem alternating_finrank_homology_eq (e : ℕ) (hd : C.d (e + 1) e = 0) :
    (∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * (Module.finrank K (C.homology n) : ℤ)) =
      ∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * (Module.finrank K (C.X n) : ℤ) := by
  simpa only [image_finrank_of_zero hd, mul_zero, add_zero] using
    (alternating_finrank_X_eq_homology_add_boundary C e).symm

theorem alternating_finrank_homology_eq_of_subsingleton (e : ℕ) [Subsingleton (C.X (e + 1))] :
    (∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * (Module.finrank K (C.homology n) : ℤ)) =
      ∑ n ∈ Finset.range (e + 1), (-1 : ℤ) ^ n * (Module.finrank K (C.X n) : ℤ) := by
  apply alternating_finrank_homology_eq C e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  calc
    (C.d (e + 1) e).hom x = (C.d (e + 1) e).hom 0 :=
      congrArg (fun z ↦ (C.d (e + 1) e).hom z) (Subsingleton.elim x 0)
    _ = 0 := map_zero _

end Bresinsky.HomologyEuler
