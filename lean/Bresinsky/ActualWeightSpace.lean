/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.TensorMonomials

/-! # Weight summands of the actual Tor space

Restriction to the coefficient field allows projection on total monomial and
word weight. The range in each tensor term is preserved by the differential.
Its inclusion and projection split as chain maps. Transport along the Koszul
resolution comparison gives the corresponding summand inside the actual Tor
space, including in degree zero.
-/

@[expose] public noncomputable section

set_option maxRecDepth 8192

namespace Bresinsky.ActualWeightSpace

open CategoryTheory

universe u

variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)

/-- The tensor complex with the same scalar restriction as the Tor comparison. -/
abbrev restrictedComplex : ChainComplex (ModuleCat.{u} K) ℕ :=
  ((ModuleCat.restrictScalars.{u} (algebraMap K (Koszul.RingOf K e))).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj
      (GradedTorBasics.tensorResolutionComplex K g (Koszul.resolution K e))

def expand (n : ℕ) : (restrictedComplex K g).X n →ₗ[K] WeightProjection.Chains K g :=
  (TensorMonomials.supported K g n).subtype.comp
    (TensorMonomials.resolutionCoordinates K g n).toLinearMap

theorem expand_injective (n : ℕ) : Function.Injective (expand K g n) := by
  intro x y h
  exact (TensorMonomials.resolutionCoordinates K g n).injective (Subtype.ext h)

def supportedProject (n h : ℕ) :
    TensorMonomials.supported K g n →ₗ[K] TensorMonomials.supported K g n :=
  ((WeightProjection.project K g h).comp (TensorMonomials.supported K g n).subtype).codRestrict
    (TensorMonomials.supported K g n) (by
      intro x
      apply (Finsupp.mem_supported' K _).mpr
      intro b hb
      have hx := (Finsupp.mem_supported' K x.val).mp x.property b hb
      change WeightProjection.project K g h x.val b = 0
      simp [WeightProjection.project_apply, hx])

/-- Conjugate the coordinate filter by the linear equivalence on the actual term. -/
def termProjector (n h : ℕ) : (restrictedComplex K g).X n →ₗ[K] (restrictedComplex K g).X n :=
  let E := TensorMonomials.resolutionCoordinates K g n
  E.symm.toLinearMap.comp ((supportedProject K g n h).comp E.toLinearMap)

theorem expand_termProjector (n h : ℕ) (x : (restrictedComplex K g).X n) :
    expand K g n (termProjector K g n h x) = WeightProjection.project K g h (expand K g n x) := by
  let E := TensorMonomials.resolutionCoordinates K g n
  let y : TensorMonomials.supported K g n := supportedProject K g n h (E x)
  change (E (E.symm y)).val = y.val
  exact congrArg (fun v : TensorMonomials.supported K g n => v.val) (E.apply_symm_apply y)

theorem termProjector_idempotent (n h : ℕ) (x : (restrictedComplex K g).X n) :
    termProjector K g n h (termProjector K g n h x) = termProjector K g n h x := by
  apply expand_injective K g n
  simp only [expand_termProjector, WeightProjection.project_idempotent]

theorem expand_d (n : ℕ) (x : (restrictedComplex K g).X (n + 1)) :
    expand K g n ((restrictedComplex K g).d (n + 1) n x) =
      WeightProjection.boundary K g (expand K g (n + 1) x) :=
  TensorMonomials.expand_resolution_d K g n x

theorem d_projector_succ (n h : ℕ) (x : (restrictedComplex K g).X (n + 1)) :
    (restrictedComplex K g).d (n+1) n (termProjector K g (n+1) h x) =
      termProjector K g n h ((restrictedComplex K g).d (n+1) n x) := by
  apply expand_injective K g n
  simp only [expand_d, expand_termProjector]
  exact (LinearMap.congr_fun (WeightProjection.project_commutes_boundary K g h)
    (expand K g (n + 1) x)).symm

def chainProjector (h : ℕ) : restrictedComplex K g ⟶ restrictedComplex K g where
  f n := ConcreteCategory.ofHom (C := ModuleCat.{u} K)
    (X := (restrictedComplex K g).X n) (Y := (restrictedComplex K g).X n) (termProjector K g n h)
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    exact ModuleCat.hom_ext (LinearMap.ext fun x => d_projector_succ K g j h x)

@[simp] theorem chainProjector_f_hom (h n : ℕ) :
    ((chainProjector K g h).f n).hom = termProjector K g n h := rfl

theorem chainProjector_idempotent (h : ℕ) :
    chainProjector K g h ≫ chainProjector K g h = chainProjector K g h := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  change (termProjector K g n h).comp (termProjector K g n h) = termProjector K g n h
  exact LinearMap.ext (termProjector_idempotent K g n h)

theorem d_projector (h i j : ℕ) (x : (restrictedComplex K g).X i) :
    (restrictedComplex K g).d i j (termProjector K g i h x) =
      termProjector K g j h ((restrictedComplex K g).d i j x) := by
  have he := congrArg (fun f : (restrictedComplex K g).X i ⟶ (restrictedComplex K g).X j => f.hom x)
    ((chainProjector K g h).comm i j)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, chainProjector_f_hom] using he

abbrev weightTerm (n h : ℕ) : Submodule K ((restrictedComplex K g).X n) :=
  (termProjector K g n h).range

/-- The range consists exactly of chains supported in the specified weight. -/
theorem mem_weightTerm_iff (n h : ℕ) (x : (restrictedComplex K g).X n) :
    x ∈ weightTerm K g n h ↔
      ∀ b, WeightProjection.weight g b ≠ h → expand K g n x b = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ b hb
    rw [expand_termProjector, WeightProjection.project_apply, ite_eq_right hb]
  · intro hx
    refine ⟨x, expand_injective K g n ?_⟩
    rw [expand_termProjector]
    ext b
    rw [WeightProjection.project_apply]
    by_cases hb : WeightProjection.weight g b = h
    · exact if_pos hb
    · exact (if_neg hb).trans (hx b hb).symm

/-- Expanded coordinates satisfying both the Koszul length and the weight condition. -/
abbrev supportedWeight (n h : ℕ) : Submodule K (WeightProjection.Chains K g) :=
  Finsupp.supported K K (TensorMonomials.indices g n ∩ {b | WeightProjection.weight g b = h})

def weightExpand (n h : ℕ) : weightTerm K g n h →ₗ[K] supportedWeight K g n h :=
  ((expand K g n).comp (weightTerm K g n h).subtype).codRestrict _ (by
    intro x
    apply (Finsupp.mem_supported' K _).mpr
    intro b hb
    by_cases hi : b ∈ TensorMonomials.indices g n
    · exact (mem_weightTerm_iff K g n h x.val).mp x.property b (fun hw => hb ⟨hi, hw⟩)
    · exact (Finsupp.mem_supported' K _).mp
        (TensorMonomials.resolutionCoordinates K g n x.val).property b hi)

/-- Termwise coordinates for linking maps defined on homogeneous monomial-word chains. -/
def weightCoordinates (n h : ℕ) : weightTerm K g n h ≃ₗ[K] supportedWeight K g n h := by
  apply LinearEquiv.ofBijective (weightExpand K g n h)
  constructor
  · intro x y he
    have hxy := congrArg (fun v : supportedWeight K g n h => v.val) he
    change expand K g n x.val = expand K g n y.val at hxy
    exact Subtype.ext (expand_injective K g n hxy)
  · intro y
    have hy := (Finsupp.mem_supported' K y.val).mp y.property
    let z : TensorMonomials.supported K g n := ⟨y.val, (Finsupp.mem_supported' K _).mpr
      (fun b hb => hy b (fun hi => hb hi.1))⟩
    let x := (TensorMonomials.resolutionCoordinates K g n).symm z
    have he : expand K g n x = y.val :=
      congrArg (fun v : TensorMonomials.supported K g n => v.val)
        ((TensorMonomials.resolutionCoordinates K g n).apply_symm_apply z)
    have hx : x ∈ weightTerm K g n h := (mem_weightTerm_iff K g n h x).mpr (by
      intro b hb
      rw [he]
      exact hy b (fun hi => hb hi.2))
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

@[simp] theorem weightCoordinates_val (n h : ℕ) (x : weightTerm K g n h) :
    (weightCoordinates K g n h x).val = expand K g n x.val := rfl

def weightD (h i j : ℕ) : weightTerm K g i h →ₗ[K] weightTerm K g j h :=
  (((restrictedComplex K g).d i j).hom.comp (weightTerm K g i h).subtype).codRestrict
    (weightTerm K g j h) (by
      rintro ⟨_, x, rfl⟩
      exact ⟨(restrictedComplex K g).d i j x, (d_projector K g h i j x).symm⟩)

/-- The subcomplex with the inherited tensor differential in every degree. -/
def weightComplex (h : ℕ) : ChainComplex (ModuleCat.{u} K) ℕ where
  X n := ModuleCat.of K ↥(weightTerm K g n h)
  d i j := ModuleCat.ofHom (weightD K g h i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : (restrictedComplex K g).X i ⟶ (restrictedComplex K g).X j => f x.val)
      ((restrictedComplex K g).shape i j hij)
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : (restrictedComplex K g).X i ⟶ (restrictedComplex K g).X k => f x.val)
      ((restrictedComplex K g).d_comp_d i j k)

theorem weightCoordinates_d (n h : ℕ) (x : weightTerm K g (n+1) h) :
    (weightCoordinates K g n h ((weightComplex K g h).d (n+1) n x)).val =
      WeightProjection.boundary K g (weightCoordinates K g (n+1) h x).val :=
  expand_d K g n x.val

def projectToWeight (h : ℕ) : restrictedComplex K g ⟶ weightComplex K g h where
  f n := ConcreteCategory.ofHom (C := ModuleCat.{u} K)
    (X := (restrictedComplex K g).X n) (Y := (weightComplex K g h).X n)
    (termProjector K g n h).rangeRestrict
  comm' i j _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Subtype.ext (d_projector K g h i j x)

def includeWeight (h : ℕ) : weightComplex K g h ⟶ restrictedComplex K g where
  f n := ConcreteCategory.ofHom (C := ModuleCat.{u} K)
    (X := (weightComplex K g h).X n) (Y := (restrictedComplex K g).X n)
    (weightTerm K g n h).subtype
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem project_include (h : ℕ) :
    projectToWeight K g h ≫ includeWeight K g h = chainProjector K g h :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem include_project (h : ℕ) :
    includeWeight K g h ≫ projectToWeight K g h = 𝟙 (weightComplex K g h) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨_, x, rfl⟩
  apply Subtype.ext
  change termProjector K g n h (termProjector K g n h x) = termProjector K g n h x
  exact termProjector_idempotent K g n h x

/-- Taking the short complex after restricting scalars gives the same two
maps as restricting scalars on the short complex in the resolution comparison. -/
def comparison (n : ℕ) :
    TorRanks.actualTorSpace K g n ≅ (restrictedComplex K g).homology n :=
  Koszul.actualTorSpaceIsoKoszulHomology K e g n

/-- The endomorphism induced on actual Tor by the tensor weight projection. -/
def actualTorProjector (n h : ℕ) :
    TorRanks.actualTorSpace K g n →ₗ[K] TorRanks.actualTorSpace K g n :=
  ((comparison K g n).hom ≫ HomologicalComplex.homologyMap (chainProjector K g h) n ≫
    (comparison K g n).inv).hom

def actualWeightSpace (n h : ℕ) : Submodule K (TorRanks.actualTorSpace K g n) :=
  (actualTorProjector K g n h).range

def toWeightHomology (n h : ℕ) : TorRanks.actualTorSpace K g n ⟶ (weightComplex K g h).homology n :=
  (comparison K g n).hom ≫ HomologicalComplex.homologyMap (projectToWeight K g h) n

def fromWeightHomology (n h : ℕ) : (weightComplex K g h).homology n ⟶ TorRanks.actualTorSpace K g n :=
  HomologicalComplex.homologyMap (includeWeight K g h) n ≫ (comparison K g n).inv

theorem from_to (n h : ℕ) :
    fromWeightHomology K g n h ≫ toWeightHomology K g n h = 𝟙 _ := by
  simp only [fromWeightHomology, toWeightHomology, Category.assoc, Iso.inv_hom_id_assoc,
    ← HomologicalComplex.homologyMap_comp, include_project, HomologicalComplex.homologyMap_id]

theorem to_from (n h : ℕ) :
    toWeightHomology K g n h ≫ fromWeightHomology K g n h =
      ConcreteCategory.ofHom (C := ModuleCat.{u} K)
        (X := TorRanks.actualTorSpace K g n) (Y := TorRanks.actualTorSpace K g n)
        (actualTorProjector K g n h) := by
  change _ = (comparison K g n).hom ≫ HomologicalComplex.homologyMap (chainProjector K g h) n ≫
    (comparison K g n).inv
  simp only [toWeightHomology, fromWeightHomology, ← project_include K g h,
    HomologicalComplex.homologyMap_comp, Category.assoc]

theorem to_from_apply (n h : ℕ) (y : (weightComplex K g h).homology n) :
    toWeightHomology K g n h (fromWeightHomology K g n h y) = y :=
  congrArg (fun f : (weightComplex K g h).homology n ⟶ (weightComplex K g h).homology n => f y)
    (from_to K g n h)

theorem actualTorProjector_apply (n h : ℕ) (x : TorRanks.actualTorSpace K g n) :
    actualTorProjector K g n h x = fromWeightHomology K g n h (toWeightHomology K g n h x) :=
  (congrArg (fun f : TorRanks.actualTorSpace K g n ⟶ TorRanks.actualTorSpace K g n => f x)
    (to_from K g n h)).symm

theorem actualTorProjector_idempotent (n h : ℕ) :
    (actualTorProjector K g n h).comp (actualTorProjector K g n h) = actualTorProjector K g n h := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, actualTorProjector_apply, to_from_apply]

/-- The range inside actual Tor is linearly equivalent to the homology of
the weight subcomplex, with inverse induced by inclusion. -/
def actualWeightSpaceEquiv (n h : ℕ) :
    actualWeightSpace K g n h ≃ₗ[K] (weightComplex K g h).homology n where
  __ := (toWeightHomology K g n h).hom.comp (actualWeightSpace K g n h).subtype
  invFun y := ⟨fromWeightHomology K g n h y, fromWeightHomology K g n h y, by
    rw [actualTorProjector_apply, to_from_apply]⟩
  left_inv := by
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    exact (actualTorProjector_apply K g n h (actualTorProjector K g n h x)).symm.trans
      (LinearMap.congr_fun (actualTorProjector_idempotent K g n h) x)
  right_inv y := to_from_apply K g n h y

end Bresinsky.ActualWeightSpace
