/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.RFBalance
public import Bresinsky.TypePalette
public import Bresinsky.FiveQuadratic

/-! # The almost-symmetric type bound in embedding dimension five

Separate the Frobenius gap, the good pseudo-Frobenius numbers and the bad
ones. Each labeled configuration among the bad numbers supplies a common
pair of overlapping rows. Two weak orderings of the shared coefficients
suffice to distinguish its members. This gives the count 1 + 40 + 2·216.
-/

public noncomputable section

namespace Bresinsky.MoscarielloType

open RFGood RFPatterns

private theorem bad_card_le (g : Fin 5 → ℕ) (hg : ∀ i, 0 < g i) {F : ℤ}
    (gap : ¬ IntMem (semigroup g) F) (s : Finset ℤ)
    (pf : ∀ f ∈ s, IsPseudoFrobenius (semigroup g) f)
    (refpf : ∀ f ∈ s, IsPseudoFrobenius (semigroup g) (F-f))
    (bad : ∀ f ∈ s, ¬ Good g F f) : s.card ≤ 432 := by
  classical
  let A (f : ℤ) : RFRows.Matrix :=
    if hf : f ∈ s then (RFRows.exists_matrix g hg (pf f hf)).choose else 0
  have reps (f : ℤ) (hf : f ∈ s) : RFRows.Represents g f (A f) := by
    simpa only [A, dif_pos hf] using (RFRows.exists_matrix g hg (pf f hf)).choose_spec
  let color (f : ℤ) := RFBalance.pattern (A f)
  have maps (f : ℤ) (hf : f ∈ s) : color f ∈ legalPatterns :=
    (mem_legalPatterns _).mpr (RFBalance.legal_of_bad g hg gap (pf f hf) (refpf f hf)
      (bad f hf) (reps f hf))
  have two (P : Pattern) (hP : P ∈ legalPatterns) :
      (s.filter (fun f => color f = P)).card ≤ 2 := by
    obtain ⟨i,p,j,k,q,_,_,_,hkq,hi,hp,_⟩ := exists_singleton_overlap ((mem_legalPatterns P).mp hP)
    apply RFComparison.fiber_card_le_two (g := g) (i := i) (p := p)
      (S := semigroup g) _ (AddSubmonoid.subset_closure (Set.mem_range_self j)) hkq
    · exact fun f h => pf f (Finset.mem_filter.mp h).1
    · intro f h
      have hf := (Finset.mem_filter.mp h).1
      exact RFBalance.all_bad_rows g hg gap (pf f hf) (refpf f hf) (bad f hf)
    · intro f h
      obtain ⟨hf, he⟩ := Finset.mem_filter.mp h
      refine ⟨A f i, A f p, reps f hf i, reps f hf p, ?_, ?_⟩
      · exact (congrFun he i).trans hi
      · exact (congrFun he p).trans hp
  calc
    s.card ≤ 2 * legalPatterns.card := Finset.card_le_mul_card_image_of_maps_to
      (f := color) maps 2 two
    _ = 432 := by rw [card_legalPatterns]

/-- Moscariello's bound for the type of the actual almost-symmetric semigroup. -/
theorem type_le {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ} (hg : FiveSystem S g)
    (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F) (ha : AlmostSymmetricAt S F) :
    semigroupType S ≤ 473 := by
  classical
  have hS : semigroup g = S := hg.generates
  let P := pfPalette (hasConductor_of_finite_complement hg.finite_complement)
  let D := P.erase F
  have pf (f : ℤ) (hf : f ∈ D) : IsPseudoFrobenius (semigroup g) f := by
    rw [hS]
    exact (mem_pfPalette _ f).mp (Finset.mem_erase.mp hf).2
  have refpf (f : ℤ) (hf : f ∈ D) : IsPseudoFrobenius (semigroup g) (F-f) := by
    rw [hS]
    exact reflected_pf hF.1 ha (hS ▸ pf f hf) (Finset.mem_erase.mp hf).1
  have good := good_card_le g hg.positive (F := F) (D.filter (Good g F))
    (fun f h => ⟨pf f (Finset.mem_filter.mp h).1, refpf f (Finset.mem_filter.mp h).1⟩)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have bad := bad_card_le g hg.positive (F := F) (hS.symm ▸ hF.1) (D.filter (fun f => ¬ Good g F f))
    (fun f h => pf f (Finset.mem_filter.mp h).1)
    (fun f h => refpf f (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
  have sum := D.card_filter_add_card_filter_not (Good g F)
  have hPf : F ∈ P := by
    apply (mem_pfPalette _ F).mpr
    refine ⟨hF.1, ?_⟩
    intro t _ ht
    by_contra hgap
    have hle := hF.2 (show F + (t : ℤ) ∈ {z | ¬ IntMem S z} from hgap)
    omega
  have size : D.card + 1 = P.card := Finset.card_erase_add_one hPf
  have ht : P.card = semigroupType S := pfPalette_card _
  omega

/-- Corollary 1.4(1) with the type bound discharged. -/
theorem presentation_le {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ} (hg : FiveSystem S g)
    (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F) (ha : AlmostSymmetricAt S F) :
    presentationNumber g ≤ 16779680 :=
  focused_corollary_1_4_almost hg hF ha (fun _ _ hF' ha' => type_le hg hF' ha')

end Bresinsky.MoscarielloType
