/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.BucketPartition
public import Bresinsky.MixedQuadratic
public import Bresinsky.Reindex
public import Bresinsky.FiveSystem

/-! # The quadratic presentation bound in embedding dimension five -/

@[expose] public section

namespace Bresinsky

theorem FiveSystem.positive {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} (hs : FiveSystem S g) :
    ∀ i, 0 < g i := by
  intro i
  have h : g i ∈ atoms S := by rw [hs.minimal]; exact ⟨i, rfl⟩
  exact Nat.pos_of_ne_zero h.2.1

theorem mixed_bound_all_partitions (g : Fin 5 → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) (s : Finset ℕ)
    {A B : Partitions.Block} {o : Fin 5} (hv : ValidBlockPair A B o)
    (hs : ∀ h ∈ s, InMixed g h A B o) :
    s.card ≤ 5 * semigroupType (AddSubmonoid.closure (Set.range g)) ^ 2 := by
  obtain ⟨hA, hB, hd, hoa, hob⟩ := hv
  let σ := Reindex.blockPermutation hA hB hd hoa hob
  have hc' := (Reindex.hasConductor_comp g σ).mpr hc
  have hmix : ∀ h ∈ s, InMixed (g ∘ σ) h {0, 1} {2, 3} 4 := fun h hh =>
    (Reindex.canonical_inMixed_iff g hA hB hd hoa hob h).mpr (hs h hh)
  simpa only [Reindex.semigroupType_comp] using
    MixedQuadratic.mixed_union_bound (g ∘ σ) hc' s hmix

/-- Focused Theorem 1.3 for an arbitrary numerical semigroup with its
ordered minimal generating system. Both the type and the minimum cardinality
are computed from the objects in the statement. -/
theorem focused_theorem_1_3 {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} (hs : FiveSystem S g) :
    presentationNumber g ≤ 5 + 75 * semigroupType S ^ 2 := by
  have hc : HasConductor (AddSubmonoid.closure (Set.range g)) := by
    rw [hs.generates]
    exact hasConductor_of_finite_complement hs.finite_complement
  rw [← hs.generates]
  apply presentationNumber_le_quadratic_of_mixed_bounds (hg := hs.positive) (hc := hc)
  intro A B o hv
  exact mixed_bound_all_partitions g hc _ hv (fun _ hh => (mem_mixedDegrees.mp hh).2)

/-- The intrinsic dimension-five hypotheses furnish such a generating
system for every numerical semigroup to which the theorem applies. -/
theorem five_atoms_presentation_bound {S : AddSubmonoid ℕ} (hc : {k : ℕ | k ∉ S}.Finite)
    (hd : (atoms S).ncard = 5) :
    ∃ g : Fin 5 → ℕ, FiveSystem S g ∧ presentationNumber g ≤ 5 + 75 * semigroupType S ^ 2 := by
  obtain ⟨g, hg⟩ := exists_fiveSystem S hc hd
  exact ⟨g, hg, focused_theorem_1_3 hg⟩

/-- Corollary 1.4(1), using the type estimate in Moscariello, Communications
in Algebra 51 (2023), Theorem 16 and Remark 17, for the input semigroup. -/
theorem focused_corollary_1_4_almost {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F)
    (ha : AlmostSymmetricAt S F)
    (hMoscariello : {n : ℕ | n ∉ S}.Finite → (atoms S).ncard = 5 →
      IsGreatest {z : ℤ | ¬ IntMem S z} F → AlmostSymmetricAt S F →
      {f : ℤ | IsPseudoFrobenius S f}.ncard ≤ 473) :
    presentationNumber g ≤ 16779680 :=
  presentationAtMost_iff.mp (almostSymmetric_bound_of_quadratic hg hF ha
    (presentationAtMost_iff.mpr (focused_theorem_1_3 hg)) hMoscariello)

/-- Corollary 1.4(2) with an explicit bound uniform over the whole family. -/
theorem focused_corollary_1_4_family {ι : Type*} (S : ι → AddSubmonoid ℕ)
    (g : ι → Fin 5 → ℕ) (hg : ∀ i, FiveSystem (S i) (g i)) (T : ℕ)
    (ht : ∀ i, semigroupType (S i) ≤ T) : ∀ i, presentationNumber (g i) ≤ 5 + 75 * T ^ 2 := by
  intro i
  exact presentationAtMost_iff.mp (family_bound_of_quadratic S g T ht
    (fun j => presentationAtMost_iff.mpr (focused_theorem_1_3 (hg j))) i)

end Bresinsky
