/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.TopTypeBasics
public import Bresinsky.WeightQuotientMatrix
import all Bresinsky.WeightQuotientMatrix

/-! # The penultimate Koszul–Tor rank counts signed pseudo-Frobenius gaps

At length e the full simplex has just one face. Its relative class survives
exactly when it is missing and all its facets are present. The signed
exponent obtained by subtracting the sum of the generators is then a
pseudo-Frobenius gap. All ranks below are for the actual Tor weight spaces.
-/

public noncomputable section

namespace Bresinsky.TopBettiType

open ActualWeightSpace GeneralWeightSupport WeightBoundaryMatrix WeightRelativeRanks WeightQuotientMatrix
open MonomialBasis (degrees)
open scoped Classical

set_option maxRecDepth 8192

universe u
variable {e : ℕ} (g : Fin e → ℕ)

def residual (h : ℕ) : ℤ := (h : ℤ) - (∑ i, g i : ℕ)

theorem full_admissible_iff (h : ℕ) :
    Admissible g h Finset.univ ↔ IntMem (degrees g) (residual g h) := by
  rw [WeightReflection.admissible_iff_signed]
  change IntMem (degrees g) ((h : ℤ) - ∑ i, (g i : ℤ)) ↔ _
  simp only [residual, Nat.cast_sum]

theorem erase_admissible_iff (h : ℕ) (i : Fin e) :
    Admissible g h (Finset.univ.erase i) ↔ IntMem (degrees g) (residual g h + g i) := by
  rw [WeightReflection.admissible_iff_signed]
  change IntMem (degrees g) ((h : ℤ) - ∑ j ∈ Finset.univ.erase i, (g j : ℤ)) ↔ _
  have hs := Finset.sum_erase_add Finset.univ (fun j ↦ (g j : ℤ)) (Finset.mem_univ i)
  rw [show (h : ℤ) - ∑ j ∈ Finset.univ.erase i, (g j : ℤ) = residual g h + g i by
    unfold residual
    rw [Nat.cast_sum]
    omega]

theorem pf_iff_missing_top_present_facets (hg : ∀ i, 0 < g i) (h : ℕ) :
    IsPseudoFrobenius (degrees g) (residual g h) ↔
      ¬ Admissible g h Finset.univ ∧ ∀ i, Admissible g h (Finset.univ.erase i) := by
  rw [TopTypeBasics.pf_iff_generator_translates g hg]
  simp only [full_admissible_iff, erase_admissible_iff]

private theorem full_eq (I : Subsets e e) : I.val = Finset.univ :=
  I.val.eq_univ_of_card (I.property.trans (Fintype.card_fin e).symm)

private theorem exists_erase {k : ℕ} (J : Subsets (k+1) k) :
    ∃ i : Fin (k+1), J.val = Finset.univ.erase i := by
  have hc : (J.valᶜ).card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, J.property]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  exact ⟨i, calc
    J.val = (J.valᶜ)ᶜ := (compl_compl _).symm
    _ = ({i} : Finset (Fin (k+1)))ᶜ := congrArg (fun T : Finset (Fin (k+1)) ↦ Tᶜ) hi
    _ = Finset.univ.erase i := Finset.compl_singleton i⟩

private theorem missing_top_eq (h : ℕ) (I J : MissingFace g h e) : I = J :=
  Subtype.ext (Subtype.ext ((full_eq I.val).trans (full_eq J.val).symm))

private theorem no_top (h : ℕ) (hfull : Admissible g h Finset.univ)
    (I : MissingFace g h e) : False := by
  apply I.property
  change Admissible g h I.val.val
  rwa [full_eq I.val]

variable (K : Type u) [Field K]

theorem full_simplex_top_dim :
    Module.finrank K (simplexObject K e e) = 1 := calc
  _ = Fintype.card (Subsets e e) := Module.finrank_eq_card_basis (simplexCatBasis K e e)
  _ = 1 := Fintype.card_eq_one_iff.mpr ⟨⟨Finset.univ, by simp⟩, fun I ↦ Subtype.ext (full_eq I)⟩

theorem relative_top_dim (h : ℕ) :
    Module.finrank K (relativeTerm K g h e) =
      if Admissible g h Finset.univ then 0 else 1 := by
  rw [quotient_dim_missing K g h e]
  by_cases hfull : Admissible g h Finset.univ
  · rw [if_pos hfull]
    exact Fintype.card_eq_zero_iff.mpr ⟨no_top g h hfull⟩
  · rw [if_neg hfull]
    let I : MissingFace g h e := ⟨⟨Finset.univ, by simp⟩, hfull⟩
    exact Fintype.card_eq_one_iff.mpr ⟨I, fun J ↦ missing_top_eq g h J I⟩

private abbrev blockAt (h k : ℕ) : Matrix (MissingFace g h k) (MissingFace g h (k+1)) K :=
  ComplementBoundaryRank.boundaryMatrix K (WeightQuotientMatrix.missingSet g h (k+1))
    (WeightQuotientMatrix.missingSet g h k)

private theorem rank_blockAt (h k : ℕ) :
    Module.finrank K (quotientD K g h k).range = (blockAt g K h k).rank :=
  WeightQuotientMatrix.quotient_rank_block K g h k

/-- There is no simplex column of length e+1, even before restricting to missing faces. -/
theorem incoming_rank_zero (h : ℕ) : Module.finrank K (quotientD K g h e).range = 0 := by
  rw [rank_blockAt]
  have empty : blockAt g K h e = 0 := by
    ext J I
    have hle : I.val.val.card ≤ e := by simpa using I.val.val.card_le_univ
    have heq := I.val.property
    omega
  rw [empty, Matrix.rank_zero]

private theorem rank_single_column {α β : Type*} [Fintype α] (M : Matrix β α K)
    (I : α) (same : ∀ i, i = I) (J : β) (hne : M J I ≠ 0) : M.rank = 1 := by
  have hr : Set.range M.col = {M.col I} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact congrArg M.col (same i)
    · rintro (rfl : x = M.col I)
      exact ⟨I, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, hr]
  apply finrank_span_singleton
  exact fun hz ↦ hne (congrFun hz J)

/-- When the sole column exists, its entry on the facet omitting i is a unit
sign. Its image has dimension one as soon as any such facet is missing. -/
theorem top_boundary_rank {k : ℕ} (g : Fin (k+1) → ℕ) (h : ℕ) :
    Module.finrank K (quotientD K g h k).range =
      if Admissible g h Finset.univ ∨ (∀ i, Admissible g h (Finset.univ.erase i)) then 0 else 1 := by
  rw [rank_blockAt]
  split
  · rename_i vanish
    have zero : blockAt g K h k = 0 := by
      ext J I
      rcases vanish with hfull | hall
      · exact (no_top g h hfull I).elim
      · obtain ⟨i, hi⟩ := exists_erase J.val
        exact (J.property (show Admissible g h J.val.val from hi.symm ▸ hall i)).elim
    rw [zero, Matrix.rank_zero]
  · rename_i keep
    have hfull : ¬ Admissible g h Finset.univ := fun hf ↦ keep (Or.inl hf)
    obtain ⟨i, hi⟩ : ∃ i, ¬ Admissible g h (Finset.univ.erase i) := by
      by_contra! hall
      exact keep (Or.inr hall)
    let I : MissingFace g h (k+1) := ⟨⟨Finset.univ, by simp⟩, hfull⟩
    let J : MissingFace g h k := ⟨⟨Finset.univ.erase i, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] <;>
        omega⟩, hi⟩
    apply rank_single_column K _ I (fun L ↦ missing_top_eq g h L I) J
    change ComplementOrientation.boundaryCoeff K Finset.univ (Finset.univ.erase i) ≠ 0
    rw [ComplementOrientation.boundaryCoeff_erase K _ (Finset.mem_univ i)]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem top_weight_rank (he : 2 ≤ e) (hg : ∀ i, 0 < g i) (h : ℕ) :
    Module.finrank K (actualWeightSpace K g (e-1) h) =
      if IsPseudoFrobenius (degrees g) (residual g h) then 1 else 0 := by
  cases e with
  | zero => omega
  | succ k =>
    change Module.finrank K (actualWeightSpace K g k h) = _
    letI : Module.Finite K (simplexObject K (k+1) (k+1)) := finite_simplexObject K (k+1) (k+1)
    have balance := weight_rank_plus_quotient_ranks K g h (Nat.zero_lt_succ k) k
    rw [incoming_rank_zero g K h, top_boundary_rank K g h, relative_top_dim g K h] at balance
    rw [pf_iff_missing_top_present_facets g hg h]
    by_cases hp : Admissible g h Finset.univ <;>
      by_cases hq : ∀ i, Admissible g h (Finset.univ.erase i) <;>
      simp [hp, hq] at balance ⊢ <;>
      omega

/-- Weights of the rank-one top classes in the finite Tor decomposition. -/
def topWeights (c : ℕ) : Finset ℕ :=
  (Finset.range (c + ∑ i, g i)).filter (fun h ↦ IsPseudoFrobenius (degrees g) (residual g h))

private theorem pf_bounds (he : 0 < e) (hg : ∀ i, 0 < g i) {c : ℕ}
    (hc : ∀ x, c ≤ x → x ∈ degrees g) {f : ℤ} (hf : IsPseudoFrobenius (degrees g) f) :
    0 ≤ f + (∑ i, g i : ℕ) ∧ f < (c : ℤ) := by
  let i : Fin e := ⟨0, he⟩
  obtain ⟨a, _, ha⟩ := hf.2 (g i) (MonomialBasis.generator g i).property (hg i)
  have hle : g i ≤ ∑ j, g j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (g j)) (Finset.mem_univ i)
  refine ⟨by omega, ?_⟩
  by_contra hn
  exact hf.1 ⟨f.toNat, hc _ (by omega), by omega⟩

/-- Translation by minus the sum of the generator weights gives a bijection
to all signed PF gaps. The inverse also covers negative gaps. -/
def weightEquivPF (he : 0 < e) (hg : ∀ i, 0 < g i) (c : ℕ)
    (hc : ∀ x, c ≤ x → x ∈ degrees g) :
    ↥(topWeights g c) ≃ ↥(pfPalette (S := degrees g) ⟨c, hc⟩) where
  toFun h := ⟨residual g h.val, (mem_pfPalette _ _).mpr (Finset.mem_filter.mp h.property).2⟩
  invFun f := ⟨(f.val + (∑ i, g i : ℕ)).toNat, by
    have hf := (mem_pfPalette _ _).mp f.property
    obtain ⟨hlo, hhi⟩ := pf_bounds g he hg hc hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show residual g (f.val + (∑ i, g i : ℕ)).toNat = f.val by unfold residual; omega]⟩
  left_inv h := by
    apply Subtype.ext
    change (residual g h.val + (∑ i, g i : ℕ)).toNat = h.val
    unfold residual
    omega
  right_inv f := by
    apply Subtype.ext
    change residual g (f.val + (∑ i, g i : ℕ)).toNat = f.val
    have hlo := (pf_bounds g he hg hc ((mem_pfPalette _ _).mp f.property)).1
    unfold residual
    omega

/-- The actual total Betti number in degree e−1 equals the signed semigroup type. -/
theorem bettiNumber_eq_type (he : 2 ≤ e) (hg : ∀ i, 0 < g i) (hC : HasConductor (degrees g)) :
    TorRanks.bettiNumber K g (e-1) = semigroupType (degrees g) := by
  obtain ⟨c, hc⟩ := hC
  have he' : 0 < e := by omega
  calc
    TorRanks.bettiNumber K g (e-1) =
        ∑ h ∈ Finset.range (c + ∑ i, g i), Module.finrank K (actualWeightSpace K g (e-1) h) :=
      (finite_and_bettiNumber_eq_sum g K he' hc (e-1)).2
    _ = ∑ h ∈ Finset.range (c + ∑ i, g i),
          if IsPseudoFrobenius (degrees g) (residual g h) then 1 else 0 :=
      Finset.sum_congr rfl fun h _ ↦ top_weight_rank g K he hg h
    _ = (topWeights g c).card := by rw [topWeights, Finset.card_filter]
    _ = (pfPalette (S := degrees g) ⟨c, hc⟩).card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr (weightEquivPF g he' hg c hc)
    _ = semigroupType (degrees g) := pfPalette_card _

theorem bettiNumber_eq_type_of_cofinite (he : 2 ≤ e) (hg : ∀ i, 0 < g i)
    (hf : {x : ℕ | x ∉ degrees g}.Finite) :
    TorRanks.bettiNumber K g (e-1) = semigroupType (degrees g) :=
  bettiNumber_eq_type g K he hg (hasConductor_of_finite_complement hf)

end Bresinsky.TopBettiType
