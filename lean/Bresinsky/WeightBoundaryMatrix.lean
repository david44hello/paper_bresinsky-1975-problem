/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GeneralWeightSupport
public import Bresinsky.ComplementOrientation
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.List.Nodup

/-! # Matrices of the full and homogeneous Koszul boundaries

Rows index target subsets and columns index source subsets. The orientation
coefficient takes its arguments in source, target order. Degrees count vertices,
so the map from degree one to degree zero includes the empty face.
-/

public noncomputable section

namespace Bresinsky.WeightBoundaryMatrix

open ActualWeightSpace GeneralWeightSupport ComplementOrientation

set_option maxRecDepth 8192

universe u
variable {e : ℕ}

abbrev Subsets (e n : ℕ) := {I : Finset (Fin e) // I.card = n}

private theorem sort_injective :
    Function.Injective (fun I : Finset (Fin e) => I.sort) := by
  intro I J h
  simpa only [Finset.sort_toFinset] using congrArg List.toFinset h

private theorem eraseIdx_sort (I : Finset (Fin e)) (p : Fin I.sort.length) :
    I.sort.eraseIdx p.val = (I.erase (I.sort.get p)).sort := by
  let w := I.sort.eraseIdx p.val
  have hs : w.Pairwise (· < ·) := I.sortedLT_sort.pairwise.sublist (List.eraseIdx_sublist _ _)
  have hset : w.toFinset = I.erase (I.sort.get p) := by
    ext v
    change v ∈ (I.sort.eraseIdx p.val).toFinset ↔ v ∈ I.erase (I.sort.get p)
    rw [← (I.sort_nodup (· ≤ ·)).erase_get p, List.mem_toFinset,
      (I.sort_nodup (· ≤ ·)).mem_erase_iff, Finset.mem_erase, Finset.mem_sort]
  exact ((List.toFinset_sort (· ≤ ·) hs.nodup).mpr (hs.imp fun h => le_of_lt h)).symm.trans
    (congrArg (fun s : Finset (Fin e) => s.sort) hset)

variable (K : Type u) [Field K]

/-- Coefficient of the sorted target word in the boundary of the sorted source word. -/
theorem sorted_boundary_coeff (I J : Finset (Fin e)) :
    (Koszul.boundary (fun _ : Fin e => (1 : K)) (Koszul.face K I.sort)) J.sort =
      boundaryCoeff K I J := by
  classical
  let E := I.orderEmbOfFin (I.length_sort (· ≤ ·)).symm
  have hpos (p : Fin I.sort.length) : lowerCount I (E p) = p.val := by
    let q := Fin.cast (I.length_sort (· ≤ ·)) p
    have heq : E p = I.orderEmbOfFin rfl q := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [heq]
    exact lowerCount_orderEmbOfFin I q
  calc
    _ = ∑ p : Fin I.sort.length, coeffAt K I J (E p) := by
      rw [Koszul.simplexBoundary_face, Koszul.alternate_eq_sum K, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finsupp.smul_apply, smul_eq_mul, Koszul.face, Finsupp.single_apply]
      rw [eraseIdx_sort]
      change (-1 : K)^p.val * (if (I.erase (E p)).sort = J.sort then 1 else 0) = coeffAt K I J (E p)
      have hv : E p ∈ I := I.orderEmbOfFin_mem _ p
      by_cases hd : I.erase (E p) = J
      · have hs := congrArg (fun s : Finset (Fin e) => s.sort) hd
        simp [coeffAt, hv, hd, hs, hpos]
      · have hs : (I.erase (E p)).sort ≠ J.sort := fun he => hd (sort_injective he)
        simp [coeffAt, hv, hd, hs]
    _ = ∑ v ∈ Finset.univ.map E.toEmbedding, coeffAt K I J v :=
      (Finset.sum_map Finset.univ E.toEmbedding (coeffAt K I J)).symm
    _ = ∑ v ∈ I, coeffAt K I J v := by
      rw [show Finset.univ.map E.toEmbedding = I from I.map_orderEmbOfFin_univ _]
    _ = boundaryCoeff K I J :=
      Finset.sum_subset (Finset.subset_univ I) fun v _ hv => by simp [coeffAt, hv]

/-- Full-simplex subset basis in Koszul length n over the coefficient field. -/
def simplexBasis (e n : ℕ) : Module.Basis (Subsets e n) K (Koszul.chains K (Fin e) n) :=
  (Module.Basis.ofRepr (Finsupp.supportedEquivFinsupp (R := K) (M := K)
    (Koszul.faceSet (Fin e) n))).reindex (Koszul.faceEquivFinset e n)

theorem simplexBasis_val (n : ℕ) (I : Subsets e n) :
    (simplexBasis K e n I).val = Koszul.face K I.val.sort := by
  rw [simplexBasis, Module.Basis.reindex_apply]
  exact Finsupp.supportedEquivFinsupp_symm_single (Koszul.faceSet (Fin e) n)
    ((Koszul.faceEquivFinset e n).symm I) (1 : K)

theorem simplexBasis_repr (n : ℕ) (x : Koszul.chains K (Fin e) n) (J : Subsets e n) :
    (simplexBasis K e n).repr x J = x.val J.val.sort := by
  rw [simplexBasis, Module.Basis.repr_reindex_apply] <;> rfl

theorem simplexD_toMatrix (e n : ℕ) :
    LinearMap.toMatrix (simplexBasis K e (n+1)) (simplexBasis K e n) (simplexD K e n) =
      fun J I => boundaryCoeff K I.val J.val := by
  funext J I
  rw [LinearMap.toMatrix_apply, simplexBasis_repr, simplexD_val, simplexBasis_val]
  exact sorted_boundary_coeff K I.val J.val

theorem simplexOutgoing_succ_toMatrix (e n : ℕ) :
    LinearMap.toMatrix (simplexBasis K e (n+1)) (simplexBasis K e n)
      (simplexOutgoing K e (n+1)) = fun J I => boundaryCoeff K I.val J.val :=
  simplexD_toMatrix K e n

theorem simplexOutgoing_zero_toMatrix (e : ℕ) :
    LinearMap.toMatrix (simplexBasis K e 0) (simplexBasis K e 0)
      (simplexOutgoing K e 0) = 0 := by
  change LinearMap.toMatrix (simplexBasis K e 0) (simplexBasis K e 0) 0 = 0
  exact map_zero _

variable (g : Fin e → ℕ)

/-- Inclusion of legal n-element subsets in all n-element subsets. -/
def includeFace (n h : ℕ) (I : legalFaces g n h) : Subsets e n :=
  ⟨I.val, ((mem_legalFaces g).mp I.property).1⟩

theorem includeFace_injective (n h : ℕ) : Function.Injective (includeFace g n h) :=
  fun _ _ he => Subtype.ext (congrArg (fun J : Subsets e n => J.val) he)

theorem words_basis (n h : ℕ) (I : legalFaces g n h) :
    words g K n h (termBasis g K n h I) = simplexBasis K e n (includeFace g n h I) :=
  Subtype.ext ((words_termBasis g K n h I).trans (simplexBasis_val K n (includeFace g n h I)).symm)

theorem inclusion_commutes (n h : ℕ) :
    (simplexD K e n).comp (words g K (n+1) h) =
      (words g K n h).comp ((weightComplex K g h).d (n+1) n).hom := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((simplexD_val K n (words g K (n+1) h x)).trans (words_d g K n h x).symm)

/-- In coordinates the inclusion extends a legal-subset chain by zero on the other subsets. -/
theorem inclusion_coordinates (n h : ℕ) :
    (simplexBasis K e n).repr.toLinearMap.comp (words g K n h) =
      (Finsupp.lmapDomain K K (includeFace g n h)).comp (termBasis g K n h).repr.toLinearMap := by
  apply (termBasis g K n h).ext
  intro I
  change (simplexBasis K e n).repr (words g K n h (termBasis g K n h I)) =
    Finsupp.mapDomain (includeFace g n h) ((termBasis g K n h).repr (termBasis g K n h I))
  rw [words_basis, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.mapDomain_single]

theorem inclusion_toMatrix (n h : ℕ) :
    LinearMap.toMatrix (termBasis g K n h) (simplexBasis K e n) (words g K n h) =
      fun J I => if includeFace g n h I = J then (1 : K) else 0 := by
  funext J I
  rw [LinearMap.toMatrix_apply, words_basis, Module.Basis.repr_self, Finsupp.single_apply]

theorem repr_words (n h : ℕ) (x : weightTerm K g n h) (J : legalFaces g n h) :
    (simplexBasis K e n).repr (words g K n h x) (includeFace g n h J) =
      (termBasis g K n h).repr x J := by
  have he := LinearMap.congr_fun (inclusion_coordinates K g n h) x
  change (simplexBasis K e n).repr (words g K n h x) =
    Finsupp.mapDomain (includeFace g n h) ((termBasis g K n h).repr x) at he
  rw [he, Finsupp.mapDomain_apply_of_injective (includeFace_injective g n h)]

/-- The actual weight differential is the submatrix on legal target rows and legal source columns. -/
theorem weight_toMatrix (n h : ℕ) :
    LinearMap.toMatrix (termBasis g K (n+1) h) (termBasis g K n h)
      ((weightComplex K g h).d (n+1) n).hom = fun J I => boundaryCoeff K I.val J.val := by
  funext J I
  let d : weightTerm K g (n+1) h →ₗ[K] weightTerm K g n h := weightD K g h (n+1) n
  let x : weightTerm K g (n+1) h := termBasis g K (n+1) h I
  change LinearMap.toMatrix (termBasis g K (n+1) h) (termBasis g K n h) d J I =
    boundaryCoeff K I.val J.val
  have hw : (words g K n h (d x)).val =
      Koszul.boundary (fun _ : Fin e => (1 : K)) (Koszul.face K I.val.sort) :=
    (words_d g K n h x).trans (congrArg (Koszul.boundary (fun _ : Fin e => (1 : K)))
      (words_termBasis g K (n+1) h I))
  calc
    _ = (termBasis g K n h).repr (d x) J :=
      LinearMap.toMatrix_apply (termBasis g K (n+1) h) (termBasis g K n h) d J I
    _ = (simplexBasis K e n).repr (words g K n h (d x)) (includeFace g n h J) :=
      (repr_words K g n h (d x) J).symm
    _ = (words g K n h (d x)).val J.val.sort := simplexBasis_repr K n _ (includeFace g n h J)
    _ = _ := (congrArg (fun z : Koszul.Words K (Fin e) => z J.val.sort) hw).trans
      (sorted_boundary_coeff K I.val J.val)

end Bresinsky.WeightBoundaryMatrix
