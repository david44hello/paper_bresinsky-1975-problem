/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ActualWeightSpace
public import Bresinsky.GeneratorGraph
public import Bresinsky.GraphHomology
import all Bresinsky.GeneratorGraph
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! # The first Tor weight space and the generator graph

In length two we orient each edge by the original generator indices.
Deleting the first index leaves the target with positive sign. The
augmentation records the coefficient of the empty word in length zero.
-/

public noncomputable section

namespace Bresinsky.FirstWeight

open CategoryTheory
open GeneratorGraph (Vertex graph)

universe u
variable {e : ℕ} (g : Fin e → ℕ) (h : ℕ)

abbrev indexSet (k : ℕ) : Set (WeightProjection.Index g) :=
  TensorMonomials.indices g k ∩ {b | WeightProjection.weight g b = h}

abbrev Idx (k : ℕ) := ↥(indexSet g h k)

abbrev Edge := {p : Vertex g h × Vertex g h // p.1.val < p.2.val ∧ (graph g h).Adj p.1 p.2}

private theorem residual_iff (t : ℕ) :
    IntMem (MonomialBasis.degrees g) ((h : ℤ) - t) ↔
      ∃ s : MonomialBasis.degrees g, s.val + t = h := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨⟨s, hs⟩, by change s + t = h; omega⟩
  · rintro ⟨s, hs⟩
    exact ⟨s.val, s.property, by omega⟩

private theorem singleton_iff (i : Fin e) :
    SignedDivisorFace (MonomialBasis.degrees g) g h {i} ↔
      ∃ s : MonomialBasis.degrees g, s.val + g i = h := by
  simpa only [SignedDivisorFace, Finset.sum_singleton] using residual_iff g h (g i)

private theorem pair_iff (i j : Fin e) (hne : i ≠ j) :
    SignedDivisorFace (MonomialBasis.degrees g) g h {i, j} ↔
      ∃ s : MonomialBasis.degrees g, s.val + (g i + g j) = h := by
  simpa [SignedDivisorFace, Finset.sum_insert, hne] using residual_iff g h (g i + g j)

private theorem index_ext_word {k : ℕ} {a b : Idx g h k} (hw : a.val.2 = b.val.2) : a = b := by
  apply Subtype.ext
  refine Prod.ext ?_ hw
  apply Subtype.ext
  have ha : a.val.1.val + (a.val.2.map g).sum = h := a.property.2
  have hb : b.val.1.val + (b.val.2.map g).sum = h := b.property.2
  rw [hw] at ha
  omega

/-- The residual exponent for a vertex is witnessed by its singleton divisor face. -/
theorem vertex_residual_exists (i : Vertex g h) :
    ∃ s : MonomialBasis.degrees g, s.val + g i.val = h :=
  (singleton_iff g h i.val).mp i.property

/-- The residual exponent for an ordered edge is witnessed by adjacency. -/
theorem edge_residual_exists (p : Edge g h) :
    ∃ s : MonomialBasis.degrees g, s.val + (g p.val.1.val + g p.val.2.val) = h := by
  have hadj : SignedDivisorFace (MonomialBasis.degrees g) g h {p.val.1.val, p.val.2.val} :=
    p.property.2.2
  exact (pair_iff g h _ _ p.property.1.ne).mp hadj

@[expose] def vertexIndex (i : Vertex g h) : Idx g h 1 := by
  let q := vertex_residual_exists g h i
  refine ⟨(q.choose, [i.val]), ⟨by simp [TensorMonomials.indices, Koszul.faceSet], ?_⟩⟩
  simpa [WeightProjection.weight] using q.choose_spec

@[expose] def edgeIndex (p : Edge g h) : Idx g h 2 := by
  let i := p.val.1.val
  let j := p.val.2.val
  let q := edge_residual_exists g h p
  refine ⟨(q.choose, [i, j]), ⟨⟨List.pairwise_pair.mpr p.property.1, rfl⟩, ?_⟩⟩
  simpa [WeightProjection.weight] using q.choose_spec

@[simp] theorem vertexIndex_word (i : Vertex g h) : (vertexIndex g h i).val.2 = [i.val] := rfl
@[simp] theorem edgeIndex_word (p : Edge g h) :
    (edgeIndex g h p).val.2 = [p.val.1.val, p.val.2.val] := rfl

def vertexIndexEquiv : Vertex g h ≃ Idx g h 1 := by
  apply Equiv.ofBijective (vertexIndex g h)
  constructor
  · intro i j he
    have hw := congrArg (fun a : Idx g h 1 => a.val.2) he
    change [i.val] = [j.val] at hw
    exact Subtype.ext (List.cons.inj hw).1
  · intro a
    obtain ⟨i, hw⟩ := List.length_eq_one_iff.mp a.property.1.2
    have hr : a.val.1.val + g i = h := by
      have ha : a.val.1.val + (a.val.2.map g).sum = h := a.property.2
      simpa only [hw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ha
    let v : Vertex g h := ⟨i, (singleton_iff g h i).mpr ⟨a.val.1, hr⟩⟩
    exact ⟨v, index_ext_word g h hw.symm⟩

private theorem length_two {α : Type*} {w : List α} (hw : w.length = 2) :
    ∃ i j, w = [i, j] := by
  cases w with
  | nil => simp at hw
  | cons i w =>
    have ht : w.length = 1 := by simp only [List.length_cons] at hw; omega
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp ht
    exact ⟨i, j, rfl⟩

def edgeIndexEquiv : Edge g h ≃ Idx g h 2 := by
  apply Equiv.ofBijective (edgeIndex g h)
  constructor
  · intro x y he
    have hw := congrArg (fun a : Idx g h 2 => a.val.2) he
    change [x.val.1.val, x.val.2.val] = [y.val.1.val, y.val.2.val] at hw
    obtain ⟨hi, hj⟩ := List.cons.inj hw
    exact Subtype.ext (Prod.ext (Subtype.ext hi) (Subtype.ext (List.cons.inj hj).1))
  · intro a
    obtain ⟨i, j, hw⟩ := length_two a.property.1.2
    have hij : i < j := by
      have inc := a.property.1.1
      change a.val.2.Pairwise (· < ·) at inc
      rw [hw] at inc
      exact List.pairwise_pair.mp inc
    have hr : a.val.1.val + (g i + g j) = h := by
      simpa [WeightProjection.weight, hw] using a.property.2
    let s := a.val.1
    let v : Vertex g h := ⟨i, (singleton_iff g h i).mpr
      ⟨s + MonomialBasis.generator g j, by change a.val.1.val + g j + g i = h; omega⟩⟩
    let w : Vertex g h := ⟨j, (singleton_iff g h j).mpr
      ⟨s + MonomialBasis.generator g i, by change a.val.1.val + g i + g j = h; omega⟩⟩
    let p : Edge g h := ⟨(v, w), hij,
      fun he => hij.ne (congrArg Subtype.val he), (pair_iff g h i j hij.ne).mpr ⟨s, hr⟩⟩
    exact ⟨p, index_ext_word g h hw.symm⟩

private theorem zeroIndex_eq (a b : Idx g h 0) : a = b :=
  index_ext_word g h ((List.eq_nil_of_length_eq_zero a.property.1.2).trans
    (List.eq_nil_of_length_eq_zero b.property.1.2).symm)

def emptyIndex (hh : h ∈ MonomialBasis.degrees g) : Idx g h 0 :=
  ⟨(⟨h, hh⟩, []), ⟨by simp [TensorMonomials.indices, Koszul.faceSet], by simp [WeightProjection.weight]⟩⟩

theorem nonempty_zeroIndex_iff : Nonempty (Idx g h 0) ↔ h ∈ MonomialBasis.degrees g := by
  constructor
  · rintro ⟨a⟩
    have he : a.val.1.val = h := by
      simpa [WeightProjection.weight, List.eq_nil_of_length_eq_zero a.property.1.2] using a.property.2
    exact he ▸ a.val.1.property
  · exact fun hh => ⟨emptyIndex g h hh⟩

variable (K : Type u) [Field K]

abbrev Term (k : ℕ) := (ActualWeightSpace.weightComplex K g h).X k
abbrev Vertices := Vertex g h →₀ K
abbrev Edges := Edge g h →₀ K

def fromIndices (k : ℕ) : (Idx g h k →₀ K) ≃ₗ[K] Term g h K k :=
  (Finsupp.supportedEquivFinsupp (R := K) (indexSet g h k)).symm.trans
    (ActualWeightSpace.weightCoordinates K g k h).symm

def fromVertices : Vertices g h K ≃ₗ[K] Term g h K 1 :=
  (Finsupp.domLCongr (vertexIndexEquiv g h)).trans (fromIndices g h K 1)

def fromEdges : Edges g h K ≃ₗ[K] Term g h K 2 :=
  (Finsupp.domLCongr (edgeIndexEquiv g h)).trans (fromIndices g h K 2)

private abbrev coord (k : ℕ) := ActualWeightSpace.weightCoordinates K g k h

private theorem coord_injective (k : ℕ) : Function.Injective
    (fun x : Term g h K k => (coord g h K k x).val) :=
  fun _ _ he => (coord g h K k).injective (Subtype.ext he)

private theorem coord_fromIndices_single (k : ℕ) (b : Idx g h k) (a : K) :
    (coord g h K k (fromIndices g h K k (Finsupp.single b a))).val = Finsupp.single b.val a := by
  change ((coord g h K k) ((coord g h K k).symm
    ((Finsupp.supportedEquivFinsupp (R := K) (indexSet g h k)).symm (Finsupp.single b a)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  exact Finsupp.supportedEquivFinsupp_symm_single (indexSet g h k) b a

private theorem coord_vertex (i : Vertex g h) :
    (coord g h K 1 (fromVertices g h K (Finsupp.single i 1))).val =
      WeightProjection.basisWord K g (vertexIndex g h i).val := by
  rw [fromVertices, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact coord_fromIndices_single g h K 1 _ 1

private theorem coord_edge (p : Edge g h) :
    (coord g h K 2 (fromEdges g h K (Finsupp.single p 1))).val =
      WeightProjection.basisWord K g (edgeIndex g h p).val := by
  rw [fromEdges, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact coord_fromIndices_single g h K 2 _ 1

/-- Reading the empty-word coefficient is augmentation in length zero.
The empty indexing type is allowed. -/
def emptyCoefficient : Term g h K 0 →ₗ[K] K :=
  (GraphHomology.augmentation K (Idx g h 0)).comp (fromIndices g h K 0).symm.toLinearMap

private theorem mass_eq_eval (x : Idx g h 0 →₀ K) (i : Idx g h 0) :
    GraphHomology.augmentation K (Idx g h 0) x = x i := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single j a => obtain rfl := zeroIndex_eq g h i j; simp

theorem emptyCoefficient_injective : Function.Injective (emptyCoefficient g h K) := by
  intro x y he
  apply (fromIndices g h K 0).symm.injective
  ext i
  exact (mass_eq_eval g h K ((fromIndices g h K 0).symm x) i).symm.trans
    (he.trans (mass_eq_eval g h K ((fromIndices g h K 0).symm y) i))

private theorem emptyCoefficient_single (b : Idx g h 0) (a : K) :
    emptyCoefficient g h K (fromIndices g h K 0 (Finsupp.single b a)) = a := by
  simp [emptyCoefficient]

def emptyEquiv (hh : h ∈ MonomialBasis.degrees g) : Term g h K 0 ≃ₗ[K] K :=
  LinearEquiv.ofBijective (emptyCoefficient g h K) ⟨emptyCoefficient_injective g h K, fun a =>
    ⟨fromIndices g h K 0 (Finsupp.single (emptyIndex g h hh) a),
      emptyCoefficient_single g h K _ _⟩⟩

theorem lengthZero_subsingleton (hh : h ∉ MonomialBasis.degrees g) : Subsingleton (Term g h K 0) := by
  constructor
  intro x y
  apply (fromIndices g h K 0).symm.injective
  ext i
  exact (hh ((nonempty_zeroIndex_iff g h).mp ⟨i⟩)).elim

abbrev differential (k : ℕ) : Term g h K (k+1) →ₗ[K] Term g h K k :=
  ((ActualWeightSpace.weightComplex K g h).d (k+1) k).hom

private def dropped {k : ℕ} (b : Idx g h (k+1)) {i : Fin e} {v : List (Fin e)}
    (hd : Koszul.Delete i b.val.2 v) : Idx g h k :=
  ⟨(b.val.1 + MonomialBasis.generator g i, v),
    ⟨⟨b.property.1.1.sublist hd.sublist, Nat.add_right_cancel (hd.length_eq.trans b.property.1.2)⟩,
      (WeightProjection.delete_weight g b.val.1 hd).trans b.property.2⟩⟩

private theorem bd_one (s : MonomialBasis.degrees g) (i : Fin e) :
    WeightProjection.boundary K g (WeightProjection.basisWord K g (s, [i])) =
      WeightProjection.basisWord K g (s + MonomialBasis.generator g i, []) := by
  simp [WeightProjection.boundary, WeightProjection.basisWord, Koszul.alternate]

private theorem bd_two (s : MonomialBasis.degrees g) (i j : Fin e) :
    WeightProjection.boundary K g (WeightProjection.basisWord K g (s, [i, j])) =
      WeightProjection.basisWord K g (s + MonomialBasis.generator g i, [j]) -
      WeightProjection.basisWord K g (s + MonomialBasis.generator g j, [i]) := by
  simp [WeightProjection.boundary, WeightProjection.basisWord, Koszul.alternate]

section DifferentialSquares

set_option maxRecDepth 8192

theorem vertex_augmentation (i : Vertex g h) :
    emptyCoefficient g h K (differential g h K 0 (fromVertices g h K (Finsupp.single i 1))) = 1 := by
  let b := vertexIndex g h i
  let c : Idx g h 0 := dropped g h b (Koszul.Delete.head (i := i.val) [])
  have he : differential g h K 0 (fromVertices g h K (Finsupp.single i 1)) =
      fromIndices g h K 0 (Finsupp.single c 1) := by
    apply coord_injective g h K 0
    calc
      _ = WeightProjection.boundary K g
          (coord g h K 1 (fromVertices g h K (Finsupp.single i 1))).val :=
        ActualWeightSpace.weightCoordinates_d K g 0 h _
      _ = WeightProjection.basisWord K g c.val :=
        (congrArg (WeightProjection.boundary K g) (coord_vertex g h K i)).trans (bd_one g K b.val.1 i.val)
      _ = _ := (coord_fromIndices_single g h K 0 c 1).symm
  rw [he, emptyCoefficient_single]

def incidence : Edges g h K →ₗ[K] Vertices g h K :=
  Finsupp.linearCombination K (fun p : Edge g h =>
    Finsupp.single p.val.2 (1 : K) - Finsupp.single p.val.1 1)

@[simp] theorem incidence_single (p : Edge g h) :
    incidence g h K (Finsupp.single p 1) =
      Finsupp.single p.val.2 (1 : K) - Finsupp.single p.val.1 1 := by
  simp [incidence]

theorem edge_boundary (p : Edge g h) :
    differential g h K 1 (fromEdges g h K (Finsupp.single p 1)) =
      fromVertices g h K (incidence g h K (Finsupp.single p 1)) := by
  let b := edgeIndex g h p
  let i := p.val.1
  let j := p.val.2
  have di : Koszul.Delete i.val b.val.2 [j.val] := .head _
  have dj : Koszul.Delete j.val b.val.2 [i.val] := .tail _ (.head [])
  have hi : (b.val.1 + MonomialBasis.generator g i.val, [j.val]) = (vertexIndex g h j).val :=
    congrArg (fun t : Idx g h 1 => t.val)
      (index_ext_word g h (a := dropped g h b di) (b := vertexIndex g h j) rfl)
  have hj : (b.val.1 + MonomialBasis.generator g j.val, [i.val]) = (vertexIndex g h i).val :=
    congrArg (fun t : Idx g h 1 => t.val)
      (index_ext_word g h (a := dropped g h b dj) (b := vertexIndex g h i) rfl)
  apply coord_injective g h K 1
  calc
    _ = WeightProjection.boundary K g (coord g h K 2 (fromEdges g h K (Finsupp.single p 1))).val :=
      ActualWeightSpace.weightCoordinates_d K g 1 h _
    _ = WeightProjection.basisWord K g (b.val.1 + MonomialBasis.generator g i.val, [j.val]) -
        WeightProjection.basisWord K g (b.val.1 + MonomialBasis.generator g j.val, [i.val]) := by
      rw [coord_edge]
      exact bd_two g K b.val.1 i.val j.val
    _ = _ := by
      rw [hi, hj, incidence_single]
      let M : Vertices g h K →ₗ[K] WeightProjection.Chains K g :=
        (ActualWeightSpace.supportedWeight K g 1 h).subtype.comp
          ((coord g h K 1).toLinearMap.comp (fromVertices g h K).toLinearMap)
      change _ = M (Finsupp.single j 1 - Finsupp.single i 1)
      rw [map_sub]
      exact congrArg₂ (· - ·) (coord_vertex g h K j).symm (coord_vertex g h K i).symm

private theorem ext_single {I M : Type*} [AddCommGroup M] [Module K M]
    {f k : (I →₀ K) →ₗ[K] M} (hf : ∀ i, f (Finsupp.single i 1) = k (Finsupp.single i 1)) : f = k := by
  apply Finsupp.lhom_ext
  intro i a
  have he : Finsupp.single i a = a • Finsupp.single i (1 : K) := by simp [Finsupp.smul_single]
  simp only [he, map_smul, hf]

theorem augmentation_square :
    (emptyCoefficient g h K).comp ((differential g h K 0).comp (fromVertices g h K).toLinearMap) =
      GraphHomology.augmentation K (Vertex g h) := by
  apply ext_single K
  intro i
  exact (vertex_augmentation g h K i).trans (GraphHomology.augmentation_single K i 1).symm

theorem incidence_square :
    (differential g h K 1).comp (fromEdges g h K).toLinearMap =
      (fromVertices g h K).toLinearMap.comp (incidence g h K) :=
  ext_single K (edge_boundary g h K)

end DifferentialSquares

/-- One increasing orientation per edge generates all signed graph boundaries. -/
theorem incidence_range :
    (incidence g h K).range = GraphHomology.boundaries K (graph g h) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | single p a =>
      rw [incidence, Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ a (GraphHomology.edge_mem_boundaries K (graph g h) p.property.2.symm)
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, w, adj, rfl⟩
    rcases lt_trichotomy w.val v.val with lt | eq | gt
    · let p : Edge g h := ⟨(w, v), lt, adj.symm⟩
      exact ⟨Finsupp.single p 1, incidence_single g h K p⟩
    · exact (adj.ne (Subtype.ext eq.symm)).elim
    · let p : Edge g h := ⟨(v, w), gt, adj⟩
      refine ⟨-Finsupp.single p 1, ?_⟩
      rw [map_neg, incidence_single, neg_sub]

/-- Transport the concrete kernel and incoming range in a module short complex. -/
private def transportH0 {V : Type u} [AddCommGroup V] [Module K V]
    (S : ShortComplex (ModuleCat.{u} K)) (Z B : Submodule K V) (c : S.X₂ ≃ₗ[K] V)
    (hz : ∀ x : S.X₂, S.g x = 0 ↔ c x ∈ Z)
    (hb : ∀ z : V, z ∈ B ↔ ∃ x : S.X₁, c (S.f x) = z) :
    S.homology ≃ₗ[K] CycleQuot K Z B := by
  let f : LinearMap.ker S.g.hom →ₗ[K] Z :=
    (c.toLinearMap.comp (LinearMap.ker S.g.hom).subtype).codRestrict Z
      (fun x => (hz x.val).mp x.property)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (c.injective (congrArg (fun t : Z => t.val) he))
    · intro z
      obtain ⟨x, hx⟩ := c.surjective z.val
      have hm : c x ∈ Z := hx.symm ▸ z.property
      exact ⟨⟨x, (hz x).mpr hm⟩, Subtype.ext hx⟩
  let E := LinearEquiv.ofBijective f hf
  have hr : S.moduleCatToCycles.range.map E.toLinearMap = B.submoduleOf Z := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact (hb (c (S.f x))).mpr ⟨x, rfl⟩
    · intro hm
      obtain ⟨x, hx⟩ := (hb z.val).mp hm
      exact ⟨S.moduleCatToCycles x, ⟨x, rfl⟩, Subtype.ext hx⟩
  let Q : (↥(LinearMap.ker S.g.hom) ⧸ S.moduleCatToCycles.range) ≃ₗ[K] CycleQuot K Z B := by
    change _ ≃ₗ[K] (↥Z ⧸ B.submoduleOf Z)
    exact Submodule.Quotient.equiv _ _ E hr
  exact S.moduleCatHomologyIso.toLinearEquiv.trans Q

set_option maxRecDepth 8192 in
def weightHomologyEquivReducedH0 :
    (ActualWeightSpace.weightComplex K g h).homology 1 ≃ₗ[K]
      GraphHomology.ReducedH0 K (graph g h) := by
  let W := ActualWeightSpace.weightComplex K g h
  let S := W.sc' 2 1 0
  let c := (fromVertices g h K).symm
  have hz (x : S.X₂) : S.g x = 0 ↔ c x ∈ GraphHomology.cycles K (Vertex g h) := by
    have H := LinearMap.congr_fun (augmentation_square g h K) (c x)
    change emptyCoefficient g h K (S.g (fromVertices g h K (c x))) =
      GraphHomology.augmentation K (Vertex g h) (c x) at H
    rw [show fromVertices g h K (c x) = x from (fromVertices g h K).apply_symm_apply x] at H
    change S.g x = 0 ↔ GraphHomology.augmentation K (Vertex g h) (c x) = 0
    rw [← H]
    exact ⟨fun hzero => by rw [hzero, map_zero],
      fun hzero => emptyCoefficient_injective g h K
        (hzero.trans (map_zero (emptyCoefficient g h K)).symm)⟩
  have boundary (x : Edges g h K) : c (S.f (fromEdges g h K x)) = incidence g h K x := by
    apply (fromVertices g h K).injective
    rw [show fromVertices g h K (c (S.f (fromEdges g h K x))) = S.f (fromEdges g h K x)
      from (fromVertices g h K).apply_symm_apply _]
    exact LinearMap.congr_fun (incidence_square g h K) x
  have hb (z : Vertices g h K) : z ∈ GraphHomology.boundaries K (graph g h) ↔
      ∃ x : S.X₁, c (S.f x) = z := by
    rw [← incidence_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fromEdges g h K x, boundary x⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := (fromEdges g h K).surjective x
      exact ⟨y, (boundary y).symm⟩
  let I : W.homology 1 ≅ S.homology := W.homologyIsoSc' 2 1 0
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)
  exact I.toLinearEquiv.trans (transportH0 K S (GraphHomology.cycles K (Vertex g h))
    (GraphHomology.boundaries K (graph g h)) c hz hb)

/-- Actual Tor₁ in weight h computes the reduced H₀ of the generator graph,
including weights with no vertices. -/
def actualWeightSpaceEquivReducedH0 (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ) (h : ℕ) :
    ActualWeightSpace.actualWeightSpace K g 1 h ≃ₗ[K] GraphHomology.ReducedH0 K (graph g h) :=
  (ActualWeightSpace.actualWeightSpaceEquiv K g 1 h).trans (weightHomologyEquivReducedH0 g h K)

theorem actualWeightSpace_finrank (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ) (h : ℕ) :
    Module.finrank K (ActualWeightSpace.actualWeightSpace K g 1 h) =
      Nat.card (graph g h).ConnectedComponent - 1 :=
  (actualWeightSpaceEquivReducedH0 K g h).finrank_eq.trans (GraphHomology.finrank_reducedH0 K _)

end Bresinsky.FirstWeight
