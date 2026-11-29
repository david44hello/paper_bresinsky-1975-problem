/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.KoszulBoundary
public import Bresinsky.TorRanks
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Data.Finset.Sort

/-! # The polynomial free complex, its basis and the residue augmentation -/

@[expose] public section
noncomputable section
namespace Bresinsky.Koszul

open CategoryTheory
universe u

abbrev Face (e n : ℕ) := ↥(faceSet (Fin e) n)

def faceEquivFinset (e n : ℕ) : Face e n ≃ {s : Finset (Fin e) // s.card = n} where
  toFun w := ⟨w.val.toFinset, (List.toFinset_card_of_nodup w.property.1.nodup).trans w.property.2⟩
  invFun s := ⟨s.val.sort, s.val.sortedLT_sort.pairwise,
    (s.val.length_sort (· ≤ ·)).trans s.property⟩
  left_inv w := Subtype.ext ((List.toFinset_sort (· ≤ ·) w.property.1.nodup).mpr
    (w.property.1.imp fun h ↦ le_of_lt h))
  right_inv s := Subtype.ext (Finset.sort_toFinset _ _)

variable (K : Type u) [Field K] (e : ℕ)
abbrev RingOf := MvPolynomial (Fin e) K
abbrev Chain (n : ℕ) := ↥(chains (RingOf K e) (Fin e) n)
abbrev chainObject (n : ℕ) : ModuleCat.{u} (RingOf K e) := ModuleCat.of _ (Chain K e n)

/-- This basis is also the one for tensoring and for the later weight projections. -/
def chainBasis (n : ℕ) : Module.Basis (Face e n) (RingOf K e) (Chain K e n) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp (R := RingOf K e) (faceSet (Fin e) n)).symm

def subsetBasis (n : ℕ) : Module.Basis {s : Finset (Fin e) // s.card = n}
    (RingOf K e) (Chain K e n) := (chainBasis K e n).reindex (faceEquivFinset e n)

theorem chainBasis_val (n : ℕ) (w : Face e n) :
    ((chainBasis K e n w : Chain K e n) : Words (RingOf K e) (Fin e)) = face (RingOf K e) w.val := by
  simp [chainBasis, Finsupp.coe_basisSingleOne, face]

def differential (n : ℕ) : Chain K e (n+1) →ₗ[RingOf K e] Chain K e n :=
  ((boundary MvPolynomial.X).comp (chains (RingOf K e) (Fin e) (n+1)).subtype).codRestrict _
    (fun z => boundary_mem MvPolynomial.X z.property)

theorem differential_val (n : ℕ) (z : Chain K e (n+1)) :
    (differential K e n z).val = boundary MvPolynomial.X z.val := rfl

theorem differential_basis (n : ℕ) (w : Face e (n+1)) :
    (differential K e n (chainBasis K e (n+1) w)).val =
      alternate (fun i t => (MvPolynomial.X i : RingOf K e) • face (RingOf K e) t) w.val := by
  rw [differential_val, chainBasis_val, boundary_face]

theorem differential_basis_sum (n : ℕ) (w : Face e (n+1)) :
    (differential K e n (chainBasis K e (n+1) w)).val =
      ∑ p : Fin w.val.length, (((-1 : RingOf K e)^p.val) * MvPolynomial.X (w.val.get p)) •
        face (RingOf K e) (w.val.eraseIdx p.val) := by
  rw [differential_basis, alternate_eq_sum (RingOf K e)]
  simp only [smul_smul]

def complex : ChainComplex (ModuleCat.{u} (RingOf K e)) ℕ :=
  ChainComplex.of (chainObject K e) (fun n => ModuleCat.ofHom (differential K e n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (boundary_squared MvPolynomial.X z.val)))

@[simp] theorem complex_d (n : ℕ) :
    (complex K e).d (n+1) n = ModuleCat.ofHom (differential K e n) :=
  by simp [complex]

theorem chain_projective (n : ℕ) : Projective ((complex K e).X n) :=
  ModuleCat.projective_of_free (chainBasis K e n)

/-- Evaluate the coefficient of the empty face at the polynomial origin.
The target carries its given polynomial action by the same evaluation. -/
def ambientAug : Words (RingOf K e) (Fin e) →ₗ[RingOf K e] TorRanks.residueModule K e where
  toFun z := MvPolynomial.eval (fun _ : Fin e => (0 : K)) (z [])
  map_add' z t := by
    change MvPolynomial.eval _ (z [] + t []) = _ + _
    exact map_add _ _ _
  map_smul' f z := by
    change MvPolynomial.eval _ (f * z []) =
      MvPolynomial.eval _ f * MvPolynomial.eval _ (z [])
    exact map_mul _ _ _

def augmentation : Chain K e 0 →ₗ[RingOf K e] TorRanks.residueModule K e :=
  (ambientAug K e).comp (chains (RingOf K e) (Fin e) 0).subtype

theorem augmentation_surjective : Function.Surjective (augmentation K e) := by
  intro x
  let c : K := x
  refine ⟨⟨Finsupp.single [] (MvPolynomial.C c), Finsupp.single_mem_supported _ _ ⟨.nil,rfl⟩⟩, ?_⟩
  change MvPolynomial.eval (fun _ : Fin e => (0 : K))
    (Finsupp.single [] (MvPolynomial.C c : RingOf K e) ([] : List (Fin e))) = c
  simp

private theorem alternate_zero {A : Type*} [AddCommGroup A] {ι : Type*} (w : List ι) :
    alternate (fun _ _ => (0 : A)) w = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [alternate, ih]

theorem ambientAug_boundary (z : Words (RingOf K e) (Fin e)) :
    ambientAug K e (boundary MvPolynomial.X z) = 0 := by
  have onFace (w : List (Fin e)) : ambientAug K e (boundary MvPolynomial.X (face (RingOf K e) w)) = 0 := by
    rw [boundary_face]
    change (ambientAug K e).toAddMonoidHom (alternate _ w) = 0
    rw [map_alternate]
    simp only [LinearMap.toAddMonoidHom_coe, map_smul, TorRanks.residueModule_X_smul, alternate_zero]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁,ih₂]
  | single w a => rw [single_eq_smul_face a w]; simp only [map_smul, onFace, smul_zero]

def augmentationHom : chainObject K e 0 ⟶ TorRanks.residueModule K e :=
  ConcreteCategory.ofHom (C := ModuleCat (RingOf K e)) (augmentation K e)

def augmentationMap : complex K e ⟶
    (ChainComplex.single₀ (ModuleCat.{u} (RingOf K e))).obj (TorRanks.residueModule K e) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨augmentationHom K e, by
    rw [complex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => ambientAug_boundary K e z.val)⟩

@[simp] theorem augmentationMap_f_zero : (augmentationMap K e).f 0 = augmentationHom K e :=
  by unfold augmentationMap; apply ChainComplex.toSingle₀Equiv_symm_apply_f_zero

end Bresinsky.Koszul
end
