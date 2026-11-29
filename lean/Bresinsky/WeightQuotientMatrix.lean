/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CoordinateQuotient
public import Bresinsky.WeightReflection
public import Bresinsky.WeightRelativeRanks
public import Bresinsky.WeightBoundaryMatrix
public import Bresinsky.ComplementBoundaryRank
import all Bresinsky.WeightReflection
import all Bresinsky.WeightRelativeRanks
import all Bresinsky.WeightBoundaryMatrix

/-!
# Relative simplex ranks at the reflected weight

The present submodule is spanned by admissible subsets. Its quotient retains
the other rows and columns of the full boundary matrix. Complement exchanges
these missing columns with reflected target rows and missing rows with
reflected source columns. The signed transpose comparison preserves rank.
-/

public noncomputable section

namespace Bresinsky.WeightQuotientMatrix

open ActualWeightSpace GeneralWeightSupport WeightBoundaryMatrix WeightRelativeRanks
open ComplementBoundaryRank (boundaryMatrix)
open scoped Classical

universe u
variable {e : ℕ}

abbrev admissibleIndex (g : Fin e → ℕ) (h k : ℕ) (I : Subsets e k) : Prop :=
  Admissible g h I.val

abbrev MissingFace (g : Fin e → ℕ) (h k : ℕ) :=
  CoordinateQuotient.Missing (admissibleIndex g h k)

private abbrev missingSet (g : Fin e → ℕ) (h k : ℕ) (I : MissingFace g h k) : Finset (Fin e) :=
  I.val.val

private abbrev legalSet (g : Fin e → ℕ) (h k : ℕ) (I : legalFaces g k h) : Finset (Fin e) := I.val

set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] (g : Fin e → ℕ)

/-- Fix the additive and scalar instances of the bundled module before supplying a basis. -/
abbrev objectBasis (X : ModuleCat.{u} K) (ι : Type*) := Module.Basis ι K X

private abbrev objectLinear (X Y : ModuleCat.{u} K) := X →ₗ[K] Y

private def basisOnObject {V : Type u} [AddCommGroup V] [Module K V] (S : Submodule K V)
    {ι : Type*} (b : Module.Basis ι K S) : objectBasis K (ModuleCat.of K ↥S) ι := by
  let idObj : ↥S ≃ₗ[K] (ModuleCat.of K ↥S) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact b.map idObj

def simplexCatBasis (e n : ℕ) : objectBasis K (simplexObject K e n) (Subsets e n) :=
  basisOnObject K (Koszul.chains K (Fin e) n) (simplexBasis K e n)

theorem finite_simplexObject (e n : ℕ) : Module.Finite K (simplexObject K e n) :=
  Module.Finite.of_basis (simplexCatBasis K e n)

private def weightCatBasis (h n : ℕ) :
    objectBasis K ((weightComplex K g h).X n) ↥(legalFaces g n h) :=
  basisOnObject K (V := (ActualWeightSpace.restrictedComplex K g).X n)
    (weightTerm K g n h) (termBasis g K n h)

abbrev objectSelected {ι : Type*} (X : ModuleCat.{u} K) (b : objectBasis K X ι) (a : ι → Prop) :=
  @CoordinateQuotient.selectedSpan K ι X _ X.isAddCommGroup X.isModule b a

private theorem object_range {α β : Type*} (X Y : ModuleCat.{u} K)
    (b : objectBasis K X α) (v : objectBasis K Y β) (a : β → Prop) (f : objectLinear K X Y)
    (inc : α → β) (hin : ∀ i, a (inc i)) (cover : ∀ j, a j → ∃ i, inc i = j)
    (onBasis : ∀ i, f (b i) = v (inc i)) : f.range = objectSelected K Y v a := by
  have inclusion : Submodule.span K (Set.range b) ≤ (objectSelected K Y v a).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨I, rfl⟩
    change f (b I) ∈ objectSelected K Y v a
    rw [onBasis]
    exact Submodule.subset_span ⟨inc I, hin I, rfl⟩
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact inclusion (b.mem_span x)
  · apply Submodule.span_le.mpr
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨j, hj⟩ := cover I hI
    exact ⟨b j, (onBasis j).trans (congrArg v hj)⟩

set_option maxHeartbeats 1000000 in
/-- Identify the word range using the same bundled carrier as the relative term. -/
theorem present_eq_selectedSpan (h k : ℕ) :
    present K g h k = objectSelected K (simplexObject K e k) (simplexCatBasis K e k)
      (admissibleIndex g h k) := by
  let X := (weightComplex K g h).X k
  let Y := simplexObject K e k
  let f : objectLinear K X Y := words g K k h
  change f.range = objectSelected K Y (simplexCatBasis K e k) (admissibleIndex g h k)
  apply object_range K X Y (weightCatBasis K g h k) (simplexCatBasis K e k)
    (admissibleIndex g h k) f (includeFace g k h)
  · exact fun I => ((mem_legalFaces g).mp I.property).2
  · intro I hI
    exact ⟨⟨I.val, (mem_legalFaces g).mpr ⟨I.property, hI⟩⟩, Subtype.ext rfl⟩
  · exact fun I => words_basis K g k h I

private def flatten (h k : ℕ) : MissingFace g h k ≃
    {I : Finset (Fin e) // I.card = k ∧ ¬ Admissible g h I} where
  toFun I := ⟨I.val.val, I.val.property, I.property⟩
  invFun I := ⟨⟨I.val, I.property.1⟩, I.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def reflectedFaces {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F)
    {h : ℕ} (hh : h < WeightReflection.cutoff g F) (k t : ℕ) (ht : t+k = e) :
    MissingFace g h k ≃ ↥(legalFaces g t (WeightReflection.cutoff g F - 1 - h)) := by
  have he : e-k = t := by omega
  let r := WeightReflection.cutoff g F - 1 - h
  let resize : ↥(legalFaces g (e-k) r) ≃ ↥(legalFaces g t r) :=
    Equiv.subtypeEquivRight (fun I => by rw [he])
  exact (flatten g h k).trans ((WeightReflection.missingEquiv g hs hh k (by omega)).trans resize)

private theorem reflectedFaces_val {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F)
    {h : ℕ} (hh : h < WeightReflection.cutoff g F) (k t : ℕ) (ht : t+k = e)
    (I : MissingFace g h k) : (reflectedFaces g hs hh k t ht I).val = (I.val.val)ᶜ := rfl

/-- Substitute the span equalities before forming the quotient map, whose
type depends on both denominators. -/
private theorem mapQ_rank_of_spans {α β : Type*} [Fintype α] [DecidableEq α] [Finite β]
    (X Y : ModuleCat.{u} K) (b : objectBasis K X α) (a : α → Prop) [DecidablePred a]
    (v : objectBasis K Y β) (c : β → Prop) (P : Submodule K X) (Q : Submodule K Y)
    (hP : P = objectSelected K X b a) (hQ : Q = objectSelected K Y v c)
    (d : objectLinear K X Y) (hd : P ≤ Q.comap d) :
    Module.finrank K (@induced K _ X Y X.isAddCommGroup X.isModule Y.isAddCommGroup Y.isModule
      P Q d hd).range =
      ((LinearMap.toMatrix b v d).submatrix (fun J : CoordinateQuotient.Missing c => J.val)
        (fun I : CoordinateQuotient.Missing a => I.val)).rank := by
  subst P
  subst Q
  exact CoordinateQuotient.finrank_range_mapQ (W := X) (V := Y) b a v c d hd

set_option maxHeartbeats 1200000 in
private theorem quotient_rank_block (h k : ℕ) :
    Module.finrank K (quotientD K g h k).range =
      (boundaryMatrix K (missingSet g h (k+1)) (missingSet g h k)).rank := by
  let X := simplexObject K e (k+1)
  let Y := simplexObject K e k
  let B : objectBasis K X (Subsets e (k+1)) := simplexCatBasis K e (k+1)
  let C : objectBasis K Y (Subsets e k) := simplexCatBasis K e k
  let D : objectLinear K X Y := simplexD K e k
  let M := LinearMap.toMatrix B C D
  let block := M.submatrix (fun J : MissingFace g h k => J.val)
    (fun I : MissingFace g h (k+1) => I.val)
  have coeff : block = boundaryMatrix K (missingSet g h (k+1)) (missingSet g h k) := by
    funext J I
    refine (LinearMap.toMatrix_apply B C D J.val I.val).trans ?_
    change (simplexBasis K e k).repr (simplexD K e k (simplexBasis K e (k+1) I.val)) J.val = _
    exact (LinearMap.toMatrix_apply (simplexBasis K e (k+1)) (simplexBasis K e k)
      (simplexD K e k) J.val I.val).symm.trans (congrFun (congrFun (simplexD_toMatrix K e k) J.val) I.val)
  have hRank := mapQ_rank_of_spans K X Y B (admissibleIndex g h (k+1)) C (admissibleIndex g h k)
    (present K g h (k+1)) (present K g h k)
    (present_eq_selectedSpan K g h (k+1)) (present_eq_selectedSpan K g h k)
    D (differential_mem K g h k)
  calc
    _ = block.rank := hRank
    _ = _ := congrArg (fun A : Matrix (MissingFace g h k) (MissingFace g h (k+1)) K => A.rank) coeff

private theorem object_matrix_rank {α β : Type*} [Fintype α] [DecidableEq α] [Finite β]
    (X Y : ModuleCat.{u} K) (B : objectBasis K X α) (C : objectBasis K Y β)
    (D : objectLinear K X Y) (M : Matrix β α K) (entries : ∀ j i, C.repr (D (B i)) j = M j i) :
    M.rank = Module.finrank K D.range := by
  have hm : LinearMap.toMatrix B C D = M := by
    funext j i
    exact (LinearMap.toMatrix_apply B C D j i).trans (entries j i)
  subst M
  have hd : Matrix.toLin B C (LinearMap.toMatrix B C D) = D := Matrix.toLin_toMatrix B C D
  exact (Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix B C D) C B).trans
    (congrArg (fun f : objectLinear K X Y => Module.finrank K f.range) hd)

set_option maxHeartbeats 1000000 in
private theorem weight_block_rank (h t : ℕ) :
    (boundaryMatrix K (legalSet g h (t+1)) (legalSet g h t)).rank =
      Module.finrank K (((weightComplex K g h).d (t+1) t).hom.range) := by
  let W := weightComplex K g h
  let d : weightTerm K g (t+1) h →ₗ[K] weightTerm K g t h := weightD K g h (t+1) t
  apply object_matrix_rank K (W.X (t+1)) (W.X t) (weightCatBasis K g h (t+1))
    (weightCatBasis K g h t) (W.d (t+1) t).hom
  intro J I
  change (termBasis g K t h).repr (d (termBasis g K (t+1) h I)) J = _
  exact (LinearMap.toMatrix_apply (termBasis g K (t+1) h) (termBasis g K t h) d J I).symm.trans
    (congrFun (congrFun (weight_toMatrix K g t h) J) I)

private theorem object_quotient_dim {α : Type*} [Fintype α]
    (X : ModuleCat.{u} K) (B : objectBasis K X α) (a : α → Prop) [DecidablePred a]
    (P : Submodule K X) (hp : P = objectSelected K X B a) :
    Module.finrank K (moduleQuot K (V := X) P) = Fintype.card (CoordinateQuotient.Missing a) := by
  subst P
  exact Module.finrank_eq_card_basis (CoordinateQuotient.missingBasis (W := X) B a)

set_option maxHeartbeats 1000000 in
theorem quotient_dim_missing (h k : ℕ) :
    Module.finrank K (relativeTerm K g h k) = Fintype.card (MissingFace g h k) :=
  object_quotient_dim K (simplexObject K e k) (simplexCatBasis K e k) (admissibleIndex g h k)
    (present K g h k) (present_eq_selectedSpan K g h k)

variable {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F)
variable {h : ℕ} (hh : h < WeightReflection.cutoff g F)

include hs hh

set_option maxHeartbeats 1000000 in
/-- The relative differential from length k+1 to k has the rank of the
actual reflected weight differential from length t+1 to t. -/
theorem quotient_rank_reflect (k t : ℕ) (ht : t+k+1 = e) :
    Module.finrank K (WeightRelativeRanks.quotientD K g h k).range =
      Module.finrank K (((ActualWeightSpace.weightComplex K g
        (WeightReflection.cutoff g F - 1 - h)).d (t+1) t).hom.range) := by
  let r := WeightReflection.cutoff g F - 1 - h
  have hsrc : t + (k+1) = e := by omega
  have hdst : (t+1) + k = e := by omega
  calc
    _ = (boundaryMatrix K (missingSet g h (k+1)) (missingSet g h k)).rank := quotient_rank_block K g h k
    _ = (boundaryMatrix K (legalSet g r (t+1)) (legalSet g r t)).rank :=
      ComplementBoundaryRank.rank_eq_of_complement K
        (missingSet g h (k+1)) (missingSet g h k) (legalSet g r (t+1)) (legalSet g r t)
        (reflectedFaces g hs hh (k+1) t hsrc) (reflectedFaces g hs hh k (t+1) hdst)
        (reflectedFaces_val g hs hh (k+1) t hsrc) (reflectedFaces_val g hs hh k (t+1) hdst)
    _ = _ := weight_block_rank K g r t

set_option maxHeartbeats 1000000 in
/-- Missing k-subsets index a basis of the quotient and complementary
legal t-subsets index a basis of the reflected weight term. -/
theorem quotient_dim_reflect (k t : ℕ) (ht : t+k = e) :
    Module.finrank K (WeightRelativeRanks.relativeTerm K g h k) =
      Module.finrank K ((ActualWeightSpace.weightComplex K g
        (WeightReflection.cutoff g F - 1 - h)).X t) := by
  let r := WeightReflection.cutoff g F - 1 - h
  calc
    _ = Fintype.card (MissingFace g h k) := quotient_dim_missing K g h k
    _ = Fintype.card ↥(legalFaces g t r) := Fintype.card_congr (reflectedFaces g hs hh k t ht)
    _ = _ := (Module.finrank_eq_card_basis (weightCatBasis K g r t)).symm

end Bresinsky.WeightQuotientMatrix
