/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ActualWeightSpace
public import Bresinsky.FiveStatements
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The zeroth Tor space of a positive monomial presentation

The degree-zero Koszul term has one empty-word basis vector per semigroup
exponent. A singleton word maps to the empty word with its exponent shifted
by the corresponding generator. Thus the constant coefficient induces the
isomorphism from zeroth homology to the coefficient field.
-/

public noncomputable section

namespace Bresinsky.ZerothBetti

open CategoryTheory ActualWeightSpace

universe u

section Coordinates

set_option maxRecDepth 8192

variable {e : ℕ} (g : Fin e → ℕ)

/-- Every nonzero generated exponent is obtained by adding one generator. -/
theorem exists_add_generator (s : MonomialBasis.degrees g) (hs : s ≠ 0) :
    ∃ (t : MonomialBasis.degrees g) (i : Fin e), s = t + MonomialBasis.generator g i := by
  have split (a : ℕ) (ha : a ∈ MonomialBasis.degrees g) :
      a = 0 ∨ ∃ t ∈ MonomialBasis.degrees g, ∃ i : Fin e, a = t + g i := by
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact Or.inr ⟨0, (MonomialBasis.degrees g).zero_mem, i, (Nat.zero_add _).symm⟩
    | zero => exact Or.inl rfl
    | add a b _ hb ia ib =>
      rcases ia with rfl | ⟨t, ht, i, he⟩
      · simpa only [Nat.zero_add] using ib
      · exact Or.inr ⟨t + b, (MonomialBasis.degrees g).add_mem ht hb, i, by omega⟩
  rcases split s.val s.property with hz | ⟨t, ht, i, he⟩
  · exact (hs (Subtype.ext hz)).elim
  · exact ⟨⟨t, ht⟩, i, Subtype.ext he⟩

private def emptyIndex (s : MonomialBasis.degrees g) : TensorMonomials.indices g 0 :=
  ⟨(s, []), List.Pairwise.nil, rfl⟩

private def singletonIndex (s : MonomialBasis.degrees g) (i : Fin e) :
    TensorMonomials.indices g 1 := ⟨(s, [i]), by simp [Koszul.faceSet, TensorMonomials.indices]⟩

variable (K : Type u) [Field K]

private def termBasis (n : ℕ) :
    Module.Basis (TensorMonomials.indices g n) K ((restrictedComplex K g).X n) :=
  Module.Basis.ofRepr ((TensorMonomials.resolutionCoordinates K g n).trans
    (Finsupp.supportedEquivFinsupp (R := K) (TensorMonomials.indices g n)))

private theorem expand_basis (n : ℕ) (b : TensorMonomials.indices g n) :
    expand K g n (termBasis g K n b) = WeightProjection.basisWord K g b.val := by
  let E := TensorMonomials.resolutionCoordinates K g n
  let F := Finsupp.supportedEquivFinsupp (R := K) (M := K) (TensorMonomials.indices g n)
  let y := F.symm (Finsupp.single b (1 : K))
  have hy : (E (E.symm y)).val = y.val :=
    congrArg (fun z : TensorMonomials.supported K g n => z.val) (E.apply_symm_apply y)
  exact hy.trans (Finsupp.supportedEquivFinsupp_symm_single (TensorMonomials.indices g n) b 1)

private theorem boundary_singleton (s : MonomialBasis.degrees g) (i : Fin e) :
    (restrictedComplex K g).d 1 0 (termBasis g K 1 (singletonIndex g s i)) =
      termBasis g K 0 (emptyIndex g (s + MonomialBasis.generator g i)) := by
  apply expand_injective K g 0
  rw [expand_d K g 0, expand_basis, expand_basis]
  simp [singletonIndex, emptyIndex, WeightProjection.basisWord, WeightProjection.boundary,
    Koszul.alternate]

private def augmentation : (restrictedComplex K g).X 0 →ₗ[K] K :=
  (termBasis g K 0).coord (emptyIndex g 0)

private theorem augmentation_unit :
    augmentation g K (termBasis g K 0 (emptyIndex g 0)) = 1 := by
  classical
  change (termBasis g K 0).repr (termBasis g K 0 (emptyIndex g 0)) (emptyIndex g 0) = 1
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem range_eq_ker (hg : ∀ i, 0 < g i) :
    ((restrictedComplex K g).d 1 0).hom.range = (augmentation g K).ker := by
  classical
  apply le_antisymm
  · apply LinearMap.range_le_ker_iff.mpr
    apply (termBasis g K 1).ext
    rintro ⟨⟨s, w⟩, hw⟩
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hw.2
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change augmentation g K ((restrictedComplex K g).d 1 0
      (termBasis g K 1 (singletonIndex g s i))) = 0
    rw [boundary_singleton]
    have hn : emptyIndex g (s + MonomialBasis.generator g i) ≠ emptyIndex g 0 := by
      intro he
      have h := congrArg (fun b : TensorMonomials.indices g 0 => (b.val.1 : ℕ)) he
      change (s : ℕ) + g i = 0 at h
      have hi := hg i
      omega
    change (termBasis g K 0).repr _ (emptyIndex g 0) = 0
    rw [Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne' hn
  · intro x hx
    let b := termBasis g K 0
    change b.repr x (emptyIndex g 0) = 0 at hx
    have hspan : Submodule.span K (b '' (b.repr x).support) ≤
        ((restrictedComplex K g).d 1 0).hom.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hj0 : j ≠ emptyIndex g 0 := by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hj) hx
      obtain ⟨⟨s, w⟩, hw⟩ := j
      obtain rfl : w = [] := List.length_eq_zero_iff.mp hw.2
      have hs : s ≠ 0 := by
        rintro rfl
        exact hj0 rfl
      obtain ⟨t, i, rfl⟩ := exists_add_generator g s hs
      exact ⟨termBasis g K 1 (singletonIndex g t i), boundary_singleton g K t i⟩
    exact hspan (b.mem_span_repr_support x)

end Coordinates

variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ)

/-- The surviving constant class identifies the actual zeroth Tor space with the field. -/
def actualTorZeroEquiv (hg : ∀ i, 0 < g i) :
    TorRanks.actualTorSpace K g 0 ≃ₗ[K] K := by
  let C := restrictedComplex K g
  let E : TorRanks.actualTorSpace K g 0 ≅ ModuleCat.of K (C.X 0 ⧸ (C.d 1 0).hom.range) :=
    comparison K g 0 ≪≫ C.isoHomologyι₀ ≪≫ C.opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      (C.sc' 1 0 0).moduleCatOpcyclesIso
  have hsurj : Function.Surjective (augmentation g K) := by
    intro c
    refine ⟨c • termBasis g K 0 (emptyIndex g 0), ?_⟩
    rw [map_smul, augmentation_unit, smul_eq_mul, mul_one]
  exact E.toLinearEquiv.trans ((Submodule.quotEquivOfEq _ _ (range_eq_ker g K hg)).trans
    ((augmentation g K).quotKerEquivOfSurjective hsurj))

/-- The zeroth ungraded Betti number of any positive monomial presentation. -/
theorem bettiNumber_zero (hg : ∀ i, 0 < g i) :
    TorRanks.bettiNumber K g 0 = 1 :=
  (actualTorZeroEquiv K g hg).finrank_eq.trans (CommSemiring.finrank_self K)

theorem bettiNumber_zero_H8 {m : ℕ} (hm : 2 ≤ m) : TorRanks.bettiNumber K (gen m) 0 = 1 :=
  bettiNumber_zero K (gen m) fun i => (gen_window hm i).1.trans_le (gen_window hm i).2.1

theorem bettiNumber_zero_fiveSystem {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ}
    (hg : FiveSystem S g) : TorRanks.bettiNumber K g 0 = 1 := by
  apply bettiNumber_zero K g
  intro i
  have hi : g i ∈ atoms S := by rw [hg.minimal]; exact ⟨i, rfl⟩
  exact Nat.pos_of_ne_zero hi.2.1

end Bresinsky.ZerothBetti
