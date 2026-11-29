/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ActualWeightSpace
public import Bresinsky.CycleQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # A cycle presentation of actual Tor with the ordinary tensor scalar action -/

@[expose] public noncomputable section

set_option maxRecDepth 8192

namespace Bresinsky.GluingTensorCycles

open CategoryTheory
open ActualWeightSpace (restrictedComplex)
open TensorMonomials (Term differential)
open scoped TensorProduct

universe u
variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)

def outgoing : (n : ℕ) → Term K g n →ₗ[K] Term K g (n-1)
  | 0 => 0
  | n+1 => differential K g n

def ordinary (n : ℕ) :
    (restrictedComplex K g).X n ≃ₗ[K] Term K g n :=
  (TensorMonomials.resolutionCoordinates K g n).trans (TensorMonomials.coordinates K g n).symm

private theorem ordinary_apply (n : ℕ) (x : (restrictedComplex K g).X n) :
    ordinary K g n x = (show Term K g n from x) :=
  (TensorMonomials.coordinates K g n).symm_apply_apply (show Term K g n from x)

theorem ordinary_d (n : ℕ) (x : (restrictedComplex K g).X (n+1)) :
    differential K g n (ordinary K g (n+1) x) =
      ordinary K g n ((restrictedComplex K g).d (n+1) n x) := by
  rw [ordinary_apply, ordinary_apply]
  apply (TensorMonomials.coordinates K g n).injective
  apply Subtype.ext
  exact (LinearMap.congr_fun (TensorMonomials.expand_differential K g n) x).trans
    (TensorMonomials.expand_resolution_d K g n x).symm

theorem ordinary_out (n : ℕ) (x : (restrictedComplex K g).X n) :
    outgoing K g n (ordinary K g n x) =
      ordinary K g (n-1) ((restrictedComplex K g).d n (n-1) x) := by
  cases n with
  | zero =>
    rw [(restrictedComplex K g).shape 0 0 (by decide)]
    exact (map_zero _).symm
  | succ n => exact ordinary_d K g n x

theorem square (n : ℕ) (x : Term K g (n+1)) :
    outgoing K g n (differential K g n x) = 0 := by
  obtain ⟨y, rfl⟩ := (ordinary K g (n+1)).surjective x
  rw [ordinary_d, ordinary_out]
  have hz := (restrictedComplex K g).d_comp_d (n+1) n (n-1)
  have hy := congrArg (fun f : (restrictedComplex K g).X (n+1) ⟶
    (restrictedComplex K g).X (n-1) => f y) hz
  change (restrictedComplex K g).d n (n-1) ((restrictedComplex K g).d (n+1) n y) = 0 at hy
  rw [hy, map_zero]

abbrev cycles (n : ℕ) := (outgoing K g n).ker
abbrev boundaries (n : ℕ) := (differential K g n).range
abbrev H (n : ℕ) := CycleQuot K (cycles K g n) (boundaries K g n)
abbrev cls (n : ℕ) := CycleQuot.classOf K (cycles K g n) (boundaries K g n)

theorem cls_surj (n : ℕ) : Function.Surjective (cls K g n) :=
  Submodule.mkQ_surjective _

theorem cls_zero (n : ℕ) (x : cycles K g n) :
    cls K g n x = 0 ↔ ∃ y, differential K g n y = x.val :=
  CycleQuot.classOf_eq_zero K _ _ x

/-- The restriction of scalars on the actual complex and the tensor terms used
by the parity splitting induce the same cycle quotient. -/
def actualEquiv (n : ℕ) : TorRanks.actualTorSpace K g n ≃ₗ[K] H K g n := by
  let C := restrictedComplex K g
  let S := C.sc' (n+1) n (n-1)
  let T := ShortComplex.moduleCatMk (differential K g n) (outgoing K g n)
    (LinearMap.ext (square K g n))
  have hn : (ComplexShape.down ℕ).next n = n-1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ k => exact ChainComplex.next_nat_succ k
  let I : S ≅ T := ShortComplex.isoMk (ordinary K g (n+1)).toModuleIso
    (ordinary K g n).toModuleIso (ordinary K g (n-1)).toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext (ordinary_d K g n)))
    (ModuleCat.hom_ext (LinearMap.ext (ordinary_out K g n)))
  let J := ActualWeightSpace.comparison K g n ≪≫
    C.homologyIsoSc' (n+1) n (n-1) (ChainComplex.prev ℕ n) hn ≪≫
    ShortComplex.homologyMapIso I ≪≫ T.moduleCatHomologyIso
  exact J.toLinearEquiv.trans (Submodule.quotEquivOfEq T.moduleCatToCycles.range
    ((boundaries K g n).submoduleOf (cycles K g n))
    (LinearMap.range_codRestrict T.g.hom.ker T.f.hom T.moduleCat_zero_apply))

end Bresinsky.GluingTensorCycles
