/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.WeightDecomposition
public import Bresinsky.FiniteProjectorRanks
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Face counts and high-weight contraction for an arbitrary semigroup presentation -/

public noncomputable section

namespace Bresinsky.GeneralWeightSupport

open CategoryTheory ActualWeightSpace

set_option maxRecDepth 8192

universe u
variable {e : ℕ} (g : Fin e → ℕ)

/-- Both conditions record that the natural subtraction gives a genuine residual exponent. -/
@[expose] def Admissible (h : ℕ) (I : Finset (Fin e)) : Prop :=
  (∑ i ∈ I, g i) ≤ h ∧ h - (∑ i ∈ I, g i) ∈ MonomialBasis.degrees g

def legalFaces (n h : ℕ) : Finset (Finset (Fin e)) := by
  classical exact Finset.univ.filter (fun I => I.card = n ∧ Admissible g h I)

@[simp] theorem mem_legalFaces {n h : ℕ} {I : Finset (Fin e)} :
    I ∈ legalFaces g n h ↔ I.card = n ∧ Admissible g h I := by
  classical simp [legalFaces]

abbrev fiber (n h : ℕ) : Set (WeightProjection.Index g) :=
  TensorMonomials.indices g n ∩ {b | WeightProjection.weight g b = h}

private def faceOf {n h : ℕ} (b : fiber g n h) : Koszul.Face e n :=
  ⟨b.val.2, b.property.1⟩

private theorem word_injOn (n h : ℕ) :
    Set.InjOn Prod.snd (fiber g n h) := by
  rintro ⟨s,w⟩ hs ⟨t,v⟩ ht he
  change w = v at he
  subst v
  have ha : s.val + (w.map g).sum = h := hs.2
  have hb : t.val + (w.map g).sum = h := ht.2
  have hst : s = t := Subtype.ext (Nat.add_right_cancel (ha.trans hb.symm))
  rw [hst]

private theorem weight_sum (n : ℕ) (w : Koszul.Face e n) :
    (∑ i ∈ (Koszul.faceEquivFinset e n w).val, g i) = (w.val.map g).sum :=
  List.sum_toFinset g w.property.1.nodup

private theorem face_admissible {n h : ℕ} (b : fiber g n h) :
    Admissible g h (Koszul.faceEquivFinset e n (faceOf g b)).val := by
  have he : b.val.1.val + (b.val.2.map g).sum = h := b.property.2
  unfold Admissible
  rw [weight_sum]
  change (b.val.2.map g).sum ≤ h ∧ h - (b.val.2.map g).sum ∈ MonomialBasis.degrees g
  refine ⟨by omega, ?_⟩
  rw [show h - (b.val.2.map g).sum = b.val.1.val by omega]
  exact b.val.1.property

private def attachResidual {n h : ℕ} (w : Koszul.Face e n)
    (ha : Admissible g h (Koszul.faceEquivFinset e n w).val) : fiber g n h := by
  rw [Admissible, weight_sum] at ha
  exact ⟨(⟨h - (w.val.map g).sum, ha.2⟩, w.val), w.property,
    show h - (w.val.map g).sum + (w.val.map g).sum = h from Nat.sub_add_cancel ha.1⟩

/-- Erasing the uniquely determined exponent bijects weight indices with legal subsets. -/
def faceEquiv (n h : ℕ) : ↥(fiber g n h) ≃ ↥(legalFaces g n h) := by
  let E := Koszul.faceEquivFinset e n
  let f (b : fiber g n h) : ↥(legalFaces g n h) :=
    ⟨(E (faceOf g b)).val, (mem_legalFaces g).mpr ⟨(E (faceOf g b)).property, face_admissible g b⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro b b' he
    have hw := E.injective (show E (faceOf g b) = E (faceOf g b') from
      Subtype.ext (congrArg (fun I : legalFaces g n h => I.val) he))
    exact Subtype.ext (word_injOn g n h b.property b'.property
      (congrArg (fun w : Koszul.Face e n => w.val) hw))
  · intro I
    obtain ⟨hcard, ha⟩ := (mem_legalFaces g).mp I.property
    let J : {s : Finset (Fin e) // s.card = n} := ⟨I.val, hcard⟩
    let w := E.symm J
    have hw : E w = J := E.apply_symm_apply J
    have hw' : Admissible g h (E w).val := by rw [hw]; exact ha
    refine ⟨attachResidual g w hw', Subtype.ext ?_⟩
    change (E w).val = J.val
    exact congrArg (fun s : {s : Finset (Fin e) // s.card = n} => s.val) hw

section Field
variable (K : Type u) [Field K]

/-- A basis of the actual chain term in weight h, including the empty word in degree zero. -/
def termBasis (n h : ℕ) : Module.Basis (legalFaces g n h) K (weightTerm K g n h) :=
  (Module.Basis.ofRepr ((weightCoordinates K g n h).trans
    (Finsupp.supportedEquivFinsupp (R := K) (fiber g n h)))).reindex (faceEquiv g n h)

theorem finite_weightTerm (n h : ℕ) : Module.Finite K (weightTerm K g n h) :=
  Module.Finite.of_basis (termBasis g K n h)

theorem finrank_weightTerm (n h : ℕ) :
    Module.finrank K (weightTerm K g n h) = (legalFaces g n h).card := by
  classical
  simpa only [Fintype.card_coe] using Module.finrank_eq_card_basis (termBasis g K n h)

theorem finite_actualWeightSpace (n h : ℕ) : Module.Finite K (actualWeightSpace K g n h) := by
  let W := weightComplex K g h
  let S := W.sc n
  letI : Module.Finite K S.X₂ := finite_weightTerm g K n h
  letI : Module.Finite K S.g.hom.ker :=
    FiniteDimensional.of_injective (K := K) (V₂ := S.X₂) S.g.hom.ker.subtype Subtype.val_injective
  letI : Module.Finite K S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite K (S.g.hom.ker ⧸ S.moduleCatToCycles.range))
  let E := (actualWeightSpaceEquiv K g n h).trans S.moduleCatHomologyIso.toLinearEquiv
  exact Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective

end Field

theorem full_of_cutoff {c h : ℕ} (hc : ∀ x, c ≤ x → x ∈ MonomialBasis.degrees g)
    (hh : c + ∑ i, g i ≤ h) (I : Finset (Fin e)) : Admissible g h I := by
  have hs : (∑ i ∈ I, g i) ≤ ∑ i, g i := Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  exact ⟨by omega, hc _ (by omega)⟩

variable (K : Type u) [Field K]

private def forgetExponent : WeightProjection.Chains K g →ₗ[K] Koszul.Words K (Fin e) :=
  Finsupp.lmapDomain K K Prod.snd

private theorem forget_basis (b : WeightProjection.Index g) :
    forgetExponent g K (WeightProjection.basisWord K g b) = Koszul.face K b.2 := by
  simp [forgetExponent, WeightProjection.basisWord, Koszul.face]

abbrev bd := Koszul.boundary (fun _ : Fin e => (1 : K))

private theorem forget_boundary :
    (forgetExponent g K).comp (WeightProjection.boundary K g) =
      (bd (e := e) K).comp (forgetExponent g K) := by
  apply Finsupp.lhom_ext
  intro b a
  have he : Finsupp.single b a = a • WeightProjection.basisWord K g b := by
    simp [WeightProjection.basisWord, Finsupp.smul_single]
  rw [he]
  simp only [LinearMap.comp_apply, map_smul, forget_basis]
  apply congrArg (fun z : Koszul.Words K (Fin e) => a • z)
  let f (i : Fin e) (v : List (Fin e)) :=
    WeightProjection.basisWord K g (b.1 + MonomialBasis.generator g i, v)
  have hb : WeightProjection.boundary K g (WeightProjection.basisWord K g b) =
      Koszul.alternate f b.2 := by simp [WeightProjection.boundary, WeightProjection.basisWord, f]
  rw [hb, Koszul.simplexBoundary_face]
  refine (Koszul.map_alternate (forgetExponent g K).toAddMonoidHom b.2 f).trans ?_
  exact Koszul.alternate_congr fun i v _ => forget_basis g K (b.1 + MonomialBasis.generator g i, v)

private theorem image_subset (n h : ℕ) :
    Prod.snd '' fiber g n h ⊆ Koszul.faceSet (Fin e) n := by
  rintro _ ⟨b, hb, rfl⟩
  exact hb.1

private theorem map_words (n h : ℕ) :
    (supportedWeight K g n h).map (forgetExponent g K) =
      Finsupp.supported K K (Prod.snd '' fiber g n h) :=
  Finsupp.lmapDomain_supported K K Prod.snd (fiber g n h)

/-- Forgetting the residual exponent embeds each weight term in the full simplex. -/
def words (n h : ℕ) : weightTerm K g n h →ₗ[K] Koszul.chains K (Fin e) n :=
  let F := (forgetExponent g K).comp ((supportedWeight K g n h).subtype.comp
    (weightCoordinates K g n h).toLinearMap)
  F.codRestrict _ fun x => by
    apply Finsupp.supported_mono (image_subset g n h)
    rw [← map_words g K n h]
    exact ⟨(weightCoordinates K g n h x).val, (weightCoordinates K g n h x).property, rfl⟩

/-- The legal-subset basis vector has one expanded coordinate, at its unique residual exponent. -/
theorem weightCoordinates_termBasis (n h : ℕ) (I : legalFaces g n h) :
    (weightCoordinates K g n h (termBasis g K n h I)).val =
      WeightProjection.basisWord K g ((faceEquiv g n h).symm I).val := by
  let b := (faceEquiv g n h).symm I
  let E := weightCoordinates K g n h
  let F := Finsupp.supportedEquivFinsupp (R := K) (M := K) (fiber g n h)
  let y := F.symm (Finsupp.single b (1 : K))
  rw [termBasis, Module.Basis.reindex_apply]
  have cancel := congrArg (fun a : supportedWeight K g n h => a.val) (E.apply_symm_apply y)
  exact cancel.trans (Finsupp.supportedEquivFinsupp_symm_single (fiber g n h) b 1)

/-- Forgetting the residual exponent keeps the increasing enumeration of the legal subset. -/
theorem words_termBasis (n h : ℕ) (I : legalFaces g n h) :
    (words g K n h (termBasis g K n h I)).val = Koszul.face K I.val.sort := by
  let b := (faceEquiv g n h).symm I
  have hi : b.val.2.toFinset = I.val :=
    congrArg (fun J : legalFaces g n h => J.val) ((faceEquiv g n h).apply_symm_apply I)
  have sorted : b.val.2.Pairwise (· < ·) := b.property.1.1
  have hw : I.val.sort = b.val.2 := by
    rw [← hi]
    exact (List.toFinset_sort (· ≤ ·) sorted.nodup).mpr (sorted.imp fun hlt => le_of_lt hlt)
  change forgetExponent g K (weightCoordinates K g n h (termBasis g K n h I)).val = _
  rw [weightCoordinates_termBasis, forget_basis, hw]

theorem words_injective (n h : ℕ) : Function.Injective (words g K n h) := by
  intro x y he
  apply (weightCoordinates K g n h).injective
  apply Subtype.ext
  exact Finsupp.mapDomain_injOn (fiber g n h) (word_injOn g n h)
    (weightCoordinates K g n h x).property (weightCoordinates K g n h y).property
    (congrArg (fun z : Koszul.chains K (Fin e) n => z.val) he)

theorem words_d (n h : ℕ) (x : weightTerm K g (n+1) h) :
    (words g K n h ((weightComplex K g h).d (n+1) n x)).val =
      Koszul.boundary (fun _ : Fin e => (1 : K)) (words g K (n+1) h x).val := by
  change forgetExponent g K (weightCoordinates K g n h ((weightComplex K g h).d (n+1) n x)).val =
    bd K (forgetExponent g K (weightCoordinates K g (n+1) h x).val)
  rw [weightCoordinates_d]
  exact LinearMap.congr_fun (forget_boundary g K) (weightCoordinates K g (n+1) h x).val

private theorem words_weightD (n h : ℕ) (x : weightTerm K g (n+1) h) :
    (words g K n h (weightD K g h (n+1) n x)).val = bd K (words g K (n+1) h x).val :=
  words_d g K n h x

private theorem image_full {h : ℕ} (hall : ∀ I, Admissible g h I) (n : ℕ) :
    Prod.snd '' fiber g n h = Koszul.faceSet (Fin e) n := by
  apply Set.Subset.antisymm (image_subset g n h)
  intro w hw
  let v : Koszul.Face e n := ⟨w, hw⟩
  let b := attachResidual g v (hall (Koszul.faceEquivFinset e n v).val)
  exact ⟨b.val, b.property, rfl⟩

/-- If all subsets divide h, exponent forgetting is onto the full augmented simplex in every length. -/
def fullSimplexEquiv {h : ℕ} (hall : ∀ I, Admissible g h I) (n : ℕ) :
    weightTerm K g n h ≃ₗ[K] Koszul.chains K (Fin e) n := by
  apply LinearEquiv.ofBijective (words g K n h)
  refine ⟨words_injective g K n h, ?_⟩
  intro y
  have hy : y.val ∈ (supportedWeight K g n h).map (forgetExponent g K) := by
    rw [map_words, image_full g hall]
    exact y.property
  obtain ⟨z, hz, he⟩ := hy
  let z' : supportedWeight K g n h := ⟨z, hz⟩
  refine ⟨(weightCoordinates K g n h).symm z', Subtype.ext ?_⟩
  change forgetExponent g K ((weightCoordinates K g n h) ((weightCoordinates K g n h).symm z')).val = _
  rw [LinearEquiv.apply_symm_apply]
  exact he

@[simp] theorem fullSimplexEquiv_apply {h : ℕ} (hall : ∀ I, Admissible g h I) (n : ℕ)
    (x : weightTerm K g n h) : fullSimplexEquiv g K hall n x = words g K n h x := by
  unfold fullSimplexEquiv
  exact LinearEquiv.ofBijective_apply (words g K n h) x

@[expose] def simplexD (e n : ℕ) :
    Koszul.chains K (Fin e) (n+1) →ₗ[K] Koszul.chains K (Fin e) n :=
  ((bd K).comp (Koszul.chains K (Fin e) (n+1)).subtype).codRestrict _
    fun z => Koszul.boundary_mem (fun _ : Fin e => (1 : K)) z.property

theorem simplexD_val (n : ℕ) (x : Koszul.chains K (Fin e) (n+1)) :
    (simplexD K e n x).val = Koszul.boundary (fun _ : Fin e => (1 : K)) x.val := rfl

/-- The outgoing differential on the full simplex is zero on the empty word. -/
@[expose] def simplexOutgoing (e : ℕ) : (n : ℕ) →
    Koszul.chains K (Fin e) n →ₗ[K] Koszul.chains K (Fin e) (n-1)
  | 0 => 0
  | n+1 => simplexD K e n

/-- The augmented simplex has the empty word in degree zero and unsigned vertex coefficients one
in the alternating deletion formula. -/
def augmentedSimplex (e : ℕ) : ChainComplex (ModuleCat.{u} K) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of K ↥(Koszul.chains K (Fin e) n))
    (fun n => ModuleCat.ofHom (simplexD K e n)) (fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun z =>
        Subtype.ext (Koszul.boundary_squared (fun _ : Fin e => (1 : K)) z.val)))

private theorem augmentedSimplex_d (e n : ℕ) :
    (augmentedSimplex K e).d (n+1) n = ModuleCat.ofHom (simplexD K e n) := by
  simp [augmentedSimplex]

/-- Beyond the common cutoff the entire actual weight complex identifies with the augmented simplex. -/
def fullSimplexIso {c h : ℕ} (hc : ∀ x, c ≤ x → x ∈ MonomialBasis.degrees g)
    (hh : c + ∑ i, g i ≤ h) : weightComplex K g h ≅ augmentedSimplex K e := by
  let hall := full_of_cutoff g hc hh
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (fullSimplexEquiv g K hall n).toModuleIso) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  rw [augmentedSimplex_d]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => Subtype.ext (words_d g K j h x).symm

private def pivot (he : 0 < e) : Fin e := ⟨0, he⟩

private theorem cone_mem (he : 0 < e) {n : ℕ} (z : Koszul.chains K (Fin e) n) :
    Koszul.simplexCone K (pivot he) z.val ∈ Koszul.chains K (Fin e) (n+1) := by
  apply Koszul.supported_induction z.property
    (fun t => Koszul.simplexCone K (pivot he) t ∈ Koszul.chains K (Fin e) (n+1))
  · simp
  · intro x y hx hy
    rw [map_add]
    exact (Koszul.chains K (Fin e) (n+1)).add_mem hx hy
  · intro w hw a
    rw [Koszul.single_eq_smul_face, map_smul]
    apply Submodule.smul_mem
    rw [Koszul.simplexCone_face]
    split_ifs with ha
    · exact Submodule.zero_mem _
    · apply Finsupp.single_mem_supported
      refine ⟨List.pairwise_cons.mpr ⟨?_, hw.1⟩, by simp [hw.2]⟩
      intro i hi
      exact lt_of_le_of_ne (show pivot he ≤ i from Nat.zero_le _) (fun eq => ha (eq.symm ▸ hi))

private theorem cone_identity (he : 0 < e) {n : ℕ} (z : Koszul.chains K (Fin e) n) :
    bd K (Koszul.simplexCone K (pivot he) z.val) + Koszul.simplexCone K (pivot he) (bd K z.val) =
      z.val := by
  apply Koszul.supported_induction z.property
    (fun t => bd K (Koszul.simplexCone K (pivot he) t) + Koszul.simplexCone K (pivot he) (bd K t) = t)
  · simp
  · intro x y hx hy
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
  · intro w hw a
    rw [Koszul.single_eq_smul_face]
    simp only [map_smul, ← smul_add]
    exact congrArg (fun z : Koszul.Words K (Fin e) => a • z)
      (Koszul.simplex_homotopy (pivot he) w hw.1 (fun i _ => Nat.zero_le i))

private theorem boundary_empty (z : Koszul.chains K (Fin e) 0) : bd K z.val = 0 := by
  apply Koszul.supported_induction z.property (fun t => bd K t = 0) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  intro w hw a
  obtain rfl : w = [] := List.length_eq_zero_iff.mp hw.2
  rw [Koszul.single_eq_smul_face, map_smul, show bd K (Koszul.face K ([] : List (Fin e))) = 0
    from Koszul.boundary_nil _, smul_zero]

private def simplexConeMap (he : 0 < e) (n : ℕ) :
    Koszul.chains K (Fin e) n →ₗ[K] Koszul.chains K (Fin e) (n+1) :=
  ((Koszul.simplexCone K (pivot he)).comp (Koszul.chains K (Fin e) n).subtype).codRestrict _
    (cone_mem K he)

/-- The full augmented simplex is exact at every length when it has a vertex. -/
theorem simplex_exact (he : 0 < e) (n : ℕ) :
    (simplexD K e n).range = (simplexOutgoing K e n).ker := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    cases n with
    | zero => rfl
    | succ n =>
      apply Subtype.ext
      exact Koszul.boundary_squared (fun _ : Fin e => (1 : K)) x.val
  · intro hz
    have closed : bd K z.val = 0 := by
      cases n with
      | zero => exact boundary_empty K z
      | succ n =>
        exact congrArg (fun y : Koszul.chains K (Fin e) n => y.val)
          (show simplexD K e n z = 0 from hz)
    refine ⟨simplexConeMap K he n z, Subtype.ext ?_⟩
    change bd K (Koszul.simplexCone K (pivot he) z.val) = z.val
    simpa only [closed, map_zero, add_zero] using cone_identity K he z

/-- The simplex cone transported back to the actual homogeneous tensor terms. -/
def weightCone {h : ℕ} (hall : ∀ I, Admissible g h I) (he : 0 < e) (n : ℕ) :
    weightTerm K g n h →ₗ[K] weightTerm K g (n+1) h :=
  (fullSimplexEquiv g K hall (n+1)).symm.toLinearMap.comp
    ((simplexConeMap K he n).comp (words g K n h))

private theorem words_cone {h : ℕ} (hall : ∀ I, Admissible g h I) (he : 0 < e)
    (n : ℕ) (x : weightTerm K g n h) :
    (words g K (n+1) h (weightCone g K hall he n x)).val =
      Koszul.simplexCone K (pivot he) (words g K n h x).val :=
  congrArg (fun z : Koszul.chains K (Fin e) (n+1) => z.val)
    ((fullSimplexEquiv g K hall (n+1)).apply_symm_apply
      (simplexConeMap K he n (words g K n h x)))

private theorem cone_zero {h : ℕ} (hall : ∀ I, Admissible g h I) (he : 0 < e)
    (x : weightTerm K g 0 h) :
    (weightComplex K g h).d 1 0 (weightCone g K hall he 0 x) = x := by
  apply words_injective g K 0 h
  apply Subtype.ext
  rw [words_d, words_cone]
  have eq := cone_identity K he (words g K 0 h x)
  simpa only [boundary_empty, map_zero, add_zero] using eq

private theorem cone_succ {h : ℕ} (hall : ∀ I, Admissible g h I) (he : 0 < e) (n : ℕ)
    (x : weightTerm K g (n+1) h) :
    weightCone g K hall he n (weightD K g h (n+1) n x) +
      weightD K g h (n+2) (n+1) (weightCone g K hall he (n+1) x) = x := by
  apply words_injective g K (n+1) h
  apply Subtype.ext
  simp only [map_add, Submodule.coe_add, words_cone, words_weightD]
  rw [add_comm]
  exact cone_identity K he (words g K (n+1) h x)

/-- A contraction of the identity of the actual weight complex, including its augmentation term. -/
def contractionOfFull {h : ℕ} (hall : ∀ I, Admissible g h I) (he : 0 < e) :
    Homotopy (𝟙 (weightComplex K g h)) 0 := by
  classical
  let W := weightComplex K g h
  let H (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) : W.X i ⟶ W.X j := by
    change i + 1 = j at hij
    subst j
    exact ConcreteCategory.ofHom (C := ModuleCat.{u} K) (X := W.X i) (Y := W.X (i+1))
      (weightCone g K hall he i)
  have eq : Homotopy.nullHomotopicMap' (C := W) (D := W) H = 𝟙 W := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
        (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
        (fun j hj => by change j + 1 = 0 at hj; omega) H]
      apply ModuleCat.hom_ext
      exact LinearMap.ext (cone_zero g K hall he)
    | succ n =>
      rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)
        (show (ComplexShape.down ℕ).Rel (n+1) n from rfl) H]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let z : weightTerm K g (n+1) h := x
      change weightCone g K hall he n (weightD K g h (n+1) n z) +
        weightD K g h (n+2) (n+1) (weightCone g K hall he (n+1) z) = z
      exact cone_succ g K hall he n z
  exact eq ▸ Homotopy.nullHomotopy' (C := W) (D := W) H

def contraction_of_cutoff (he : 0 < e) {c h : ℕ} (hc : ∀ x, c ≤ x → x ∈ MonomialBasis.degrees g)
    (hh : c + ∑ i, g i ≤ h) : Homotopy (𝟙 (weightComplex K g h)) 0 :=
  contractionOfFull g K (full_of_cutoff g hc hh) he

private theorem projector_zero_of_isZero (n h : ℕ)
    (hz : Limits.IsZero ((weightComplex K g h).homology n)) : actualTorProjector K g n h = 0 := by
  let P := actualTorProjector K g n h
  letI : Subsingleton ((weightComplex K g h).homology n) := ModuleCat.subsingleton_of_isZero hz
  letI : Subsingleton ↥P.range := (actualWeightSpaceEquiv K g n h).toEquiv.subsingleton
  apply LinearMap.ext
  intro x
  exact congrArg (fun y : P.range => y.val) (Subsingleton.elim (P.rangeRestrict x) 0)

theorem projector_zero_of_cutoff (he : 0 < e) {c h : ℕ}
    (hc : ∀ x, c ≤ x → x ∈ MonomialBasis.degrees g) (hh : c + ∑ i, g i ≤ h) (n : ℕ) :
    actualTorProjector K g n h = 0 := by
  apply projector_zero_of_isZero
  apply (Limits.IsZero.iff_id_eq_zero _).mpr
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using
    (contraction_of_cutoff g K he hc hh).homologyMap_eq n

/-- All total Tor spaces are finite, with their ranks given by a common finite weight sum. -/
theorem finite_and_bettiNumber_eq_sum (he : 0 < e) {c : ℕ}
    (hc : ∀ x, c ≤ x → x ∈ MonomialBasis.degrees g) (n : ℕ) :
    Module.Finite K (TorRanks.actualTorSpace K g n) ∧ TorRanks.bettiNumber K g n =
      ∑ h ∈ Finset.range (c + ∑ i, g i), Module.finrank K (actualWeightSpace K g n h) := by
  let P := actualTorProjector K g n
  have orth : Pairwise (fun h k => (P h).comp (P k) = 0) := fun _ _ hne =>
    LinearMap.ext (WeightDecomposition.projector_orthogonal K g n hne)
  exact FiniteProjectorRanks.finite_and_finrank_eq_sum_range K P _ orth
    (actualTorProjector_idempotent K g n) (WeightDecomposition.exists_sum_projectors K g n)
    (fun _ hh => projector_zero_of_cutoff g K he hc hh n) (finite_actualWeightSpace g K n)

theorem higher_weightTerm_subsingleton {n : ℕ} (hn : e < n) (h : ℕ) :
    Subsingleton (weightTerm K g n h) := by
  have hempty : legalFaces g n h = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro I hI
    have hcard := ((mem_legalFaces g).mp hI).1
    have hle : I.card ≤ e := by simpa using I.card_le_univ
    omega
  letI : Module.Finite K ↥(weightTerm K g n h) := finite_weightTerm g K n h
  apply (Module.finrank_zero_iff (R := K) (M := ↥(weightTerm K g n h))).mp
  rw [finrank_weightTerm, hempty, Finset.card_empty]

private theorem cone_top_zero (he : 0 < e) {n : ℕ} (hn : e ≤ n)
    (z : Koszul.chains K (Fin e) n) : Koszul.simplexCone K (pivot he) z.val = 0 := by
  apply Koszul.supported_induction z.property (fun t => Koszul.simplexCone K (pivot he) t = 0)
    (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  intro w hw a
  have hcard : w.toFinset.card = n := (List.toFinset_card_of_nodup hw.1.nodup).trans hw.2
  have hle : w.toFinset.card ≤ e := by simpa using w.toFinset.card_le_univ
  have hall := w.toFinset.eq_univ_of_card (by rw [Fintype.card_fin]; omega)
  have ha : pivot he ∈ w := List.mem_toFinset.mp (by rw [hall]; exact Finset.mem_univ _)
  rw [Koszul.single_eq_smul_face, map_smul, Koszul.simplexCone_face, if_pos ha, smul_zero]

/-- In top degree a cycle has zero cone and zero boundary in the ambient full simplex.
Exponent forgetting is injective at fixed weight, even below the conductor. -/
theorem projector_zero_of_top (he : 0 < e) {n : ℕ} (hn : e ≤ n) (h : ℕ) :
    actualTorProjector K g n h = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let W := weightComplex K g h
    have cycle_zero (x : weightTerm K g (n+1) h) (hx : weightD K g h (n+1) n x = 0) : x = 0 := by
      let z := words g K (n+1) h x
      have hw0 : words g K n h (weightD K g h (n+1) n x) = 0 :=
        (congrArg (fun t : weightTerm K g n h => words g K n h t) hx).trans (words g K n h).map_zero
      have hd : bd K z.val = 0 := (words_weightD g K n h x).symm.trans
        (congrArg (fun t : Koszul.chains K (Fin e) n => t.val) hw0)
      have hz := cone_identity K he z
      simp only [cone_top_zero K he hn z, hd, map_zero, add_zero] at hz
      have hz' : words g K (n+1) h x = 0 := Subtype.ext hz.symm
      exact words_injective g K (n+1) h (hz'.trans (words g K (n+1) h).map_zero.symm)
    have hex : W.ExactAt (n+1) := by
      rw [HomologicalComplex.exactAt_iff' W (n+2) (n+1) n (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro x hx
      let z : weightTerm K g (n+1) h := x
      have hd : weightD K g h (n+1) n z = 0 := hx
      have hz : x = (0 : W.X (n+1)) := cycle_zero z hd
      exact ⟨0, (W.d (n+2) (n+1)).hom.map_zero.trans hz.symm⟩
    exact projector_zero_of_isZero g K _ _ hex.isZero_homology

/-- The total Tor space vanishes in degree e and every higher degree. -/
theorem actualTor_subsingleton_of_top (he : 0 < e) {n : ℕ} (hn : e ≤ n) :
    Subsingleton (TorRanks.actualTorSpace K g n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨s, hs⟩ := WeightDecomposition.exists_sum_projectors K g n x
  simpa only [projector_zero_of_top g K he hn, LinearMap.zero_apply, Finset.sum_const_zero] using hs.symm

theorem bettiNumber_zero_of_top (he : 0 < e) {n : ℕ} (hn : e ≤ n) :
    TorRanks.bettiNumber K g n = 0 := by
  letI := actualTor_subsingleton_of_top g K he hn
  exact Module.finrank_zero_of_subsingleton

end Bresinsky.GeneralWeightSupport
