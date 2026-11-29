/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FiveQuadratic
public import Bresinsky.MixedSymmetric
public import Bresinsky.BothSideRows
public import Bresinsky.FiveBetti

/-! # The symmetric bound of sixty in embedding dimension five -/

@[expose] public section

namespace Bresinsky

private theorem symmetric_mixed_card_le_four {g : Fin 5 → ℕ} {F : ℤ}
    (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (hs : SymmetricAt (AddSubmonoid.closure (Set.range g)) F)
    (D : Finset ℕ) {A B : Partitions.Block} {o : Fin 5} (hv : ValidBlockPair A B o) :
    (mixedDegrees g D A B o).card ≤ 4 := by
  obtain ⟨hA, hB, hd, hoa, hob⟩ := hv
  let σ := Reindex.blockPermutation hA hB hd hoa hob
  have hc' := (Reindex.hasConductor_comp g σ).mpr hc
  have hs' : SymmetricAt (AddSubmonoid.closure (Set.range (g ∘ σ))) F := by
    rwa [Reindex.closure_range_comp]
  apply MixedSymmetric.mixed_union_bound (g ∘ σ) hc' hs'
  intro h hh
  exact (Reindex.canonical_inMixed_iff g hA hB hd hoa hob h).mpr (mem_mixedDegrees.mp hh).2

/-- Focused Theorem 1.5, its presentation bound. Ten matched buckets
contribute at most four each, and the five unmatched buckets at most three. -/
theorem focused_theorem_1_5_presentation {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hs : SymmetricAt S F) : presentationNumber g ≤ 60 := by
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := by
    rw [hg.generates]
    exact hasConductor_of_finite_complement hg.finite_complement
  have hs' : SymmetricAt (AddSubmonoid.closure (Set.range g)) F := by rwa [hg.generates]
  apply presentationNumber_le_sixty_of_bucket_bounds (hg := hg.positive) (hc := hc)
  · intro i
    exact symmetric_mixed_card_le_four hc hs' _ (edgeMatch_valid i)
  · intro i
    exact symmetric_mixed_card_le_four hc hs' _ (diagonalMatch_valid i)
  · intro i
    obtain ⟨hA, hB, hd, hoa, hob⟩ := unmatched_valid i
    exact BothSideRows.nonredundant_blocks_card_le_three hs' hA hB hd hoa hob _
      (fun _ hh => (mem_nonredDegrees.mp hh).2)

/-- The Betti consequences over an arbitrary field, using the cited
basic ranks, Gorenstein self-duality and the positive-codimension Euler
identity. The support argument supplies the presentation bound. -/
theorem focused_theorem_1_5_betti (K : Type*) [Field K] {S : AddSubmonoid ℕ}
    {g : Fin 5 → ℕ} {F : ℤ} (hg : FiveSystem S g) (hs : SymmetricAt S F)
    (hZero : TorRanks.bettiNumber K g 0 = 1)
    (hFirst : TorRanks.bettiNumber K g 1 = presentationNumber g)
    (hDual : SymmetricAt S F → ∀ i : ℕ, i < 5 →
      TorRanks.bettiNumber K g i = TorRanks.bettiNumber K g (5-1-i))
    (hEuler : (∑ i ∈ Finset.range 5, (-1 : ℤ)^i * (TorRanks.bettiNumber K g i : ℤ)) = 0) :
    TorRanks.bettiNumber K g 0 = 1 ∧ TorRanks.bettiNumber K g 1 = presentationNumber g ∧
    TorRanks.bettiNumber K g 2 = 2 * presentationNumber g - 2 ∧
    TorRanks.bettiNumber K g 3 = presentationNumber g ∧ TorRanks.bettiNumber K g 4 = 1 ∧
    TorRanks.bettiNumber K g 1 ≤ 60 ∧ TorRanks.bettiNumber K g 3 ≤ 60 ∧
    TorRanks.bettiNumber K g 2 ≤ 118 :=
  five_betti_vector_of_bound K hg hs (focused_theorem_1_5_presentation hg hs)
    hZero hFirst hDual hEuler

end Bresinsky
