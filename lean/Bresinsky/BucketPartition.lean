/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.BucketSums
import Bresinsky.Reindex
import Mathlib.Data.Set.Insert

/-! # The cyclic partition of the actual five-generator degree buckets -/

@[expose] public section

namespace Bresinsky

open Partitions (Vertex Block Split edge diagonal pairs splits)

noncomputable def mixedDegrees {e : ℕ} (g : Fin e → ℕ) (D : Finset ℕ)
    (A B : Finset (Fin e)) (o : Fin e) : Finset ℕ := by
  classical exact D.filter (fun h ↦ InMixed g h A B o)

noncomputable def nonredDegrees {e : ℕ} (g : Fin e → ℕ) (D : Finset ℕ)
    (A B : Finset (Fin e)) (o : Fin e) : Finset ℕ := by
  classical exact D.filter (fun h ↦ Nonredundant g h A B o)

@[simp] theorem mem_mixedDegrees {e h : ℕ} {g : Fin e → ℕ} {D : Finset ℕ}
    {A B : Finset (Fin e)} {o : Fin e} :
    h ∈ mixedDegrees g D A B o ↔ h ∈ D ∧ InMixed g h A B o := by
  classical simp [mixedDegrees]

@[simp] theorem mem_nonredDegrees {e h : ℕ} {g : Fin e → ℕ} {D : Finset ℕ}
    {A B : Finset (Fin e)} {o : Fin e} :
    h ∈ nonredDegrees g D A B o ↔ h ∈ D ∧ Nonredundant g h A B o := by
  classical simp [nonredDegrees]

theorem nonredDegrees_subset_mixedDegrees {e : ℕ} (g : Fin e → ℕ) (D : Finset ℕ)
    (A B : Finset (Fin e)) (o : Fin e) : nonredDegrees g D A B o ⊆ mixedDegrees g D A B o := by
  intro h hh
  obtain ⟨hD, hn⟩ := mem_nonredDegrees.mp hh
  exact mem_mixedDegrees.mpr ⟨hD, Or.inl hn⟩

/-- Two disjoint two-element blocks on five vertices and their omitted index. -/
abbrev ValidBlockPair (A B : Block) (o : Vertex) : Prop :=
  A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧ o ∉ A ∧ o ∉ B

private theorem nonredundant_swap {e h : ℕ} {g : Fin e → ℕ} {A B : Finset (Fin e)} {o : Fin e}
    (hn : Nonredundant g h A B o) : Nonredundant g h B A o := by
  obtain ⟨⟨x, y, hx, hy, hsep⟩, hA, hB⟩ := hn
  exact ⟨⟨y, x, hy, hx, fun hr ↦ hsep hr.symm⟩, hB, hA⟩

theorem occupies22_iff_nonredundant (g : Vertex → ℕ) (h : ℕ) {A B : Block} {o : Vertex}
    (hv : ValidBlockPair A B o) : Occupies22 g h {A, B} ↔ Nonredundant g h A B o := by
  obtain ⟨hA, hB, hdis, hoA, hoB⟩ := hv
  have hu := Reindex.existsUnique_omitted hA hB hdis
  constructor
  · rintro ⟨X, Y, j, hpair, hjX, hjY, hn⟩
    have hset : ({X, Y} : Set Block) = {A, B} := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        congrArg (fun p : Split ↦ (p : Set Block)) hpair
    rcases Set.pair_eq_pair_iff.mp hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hj : j = o := hu.unique ⟨hjX, hjY⟩ ⟨hoA, hoB⟩
      exact hj ▸ hn
    · have hj : j = o := hu.unique ⟨hjY, hjX⟩ ⟨hoA, hoB⟩
      exact hj ▸ nonredundant_swap hn
  · intro hn
    exact ⟨A, B, o, rfl, hoA, hoB, hn⟩

theorem bucket22_eq_nonredDegrees (g : Vertex → ℕ) (D : Finset ℕ) {A B : Block} {o : Vertex}
    (hv : ValidBlockPair A B o) : bucket22 g D {A, B} = nonredDegrees g D A B o := by
  classical
  ext h
  simp only [bucket22, Finset.mem_filter, mem_nonredDegrees, occupies22_iff_nonredundant g h hv]

theorem block_compl_eq_insert {A B : Block} {o : Vertex} (hv : ValidBlockPair A B o) :
    Aᶜ = insert o B := by
  obtain ⟨hA, hB, hdis, hoA, hoB⟩ := hv
  ext j
  simp only [Finset.mem_compl, Finset.mem_insert]
  constructor
  · intro hjA
    by_cases hjB : j ∈ B
    · exact Or.inr hjB
    · exact Or.inl ((Reindex.existsUnique_omitted hA hB hdis).unique ⟨hjA, hjB⟩ ⟨hoA, hoB⟩)
  · rintro (rfl | hjB)
    · exact hoA
    · exact fun hjA ↦ Finset.disjoint_left.mp hdis hjA hjB

/-- Nonredundancy excludes the (2,3) alternative in the definition of a mixed degree. -/
theorem nonredDegrees_partition (g : Vertex → ℕ) (D : Finset ℕ) {A B : Block} {o : Vertex}
    (hc : Aᶜ = insert o B) :
    Disjoint (nonredDegrees g D A B o) (bucket23 g D A) ∧
      nonredDegrees g D A B o ∪ bucket23 g D A = mixedDegrees g D A B o := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro h hn hb
    have hn' := (mem_nonredDegrees.mp hn).2
    have hb' : Opposed g h A Aᶜ := (Finset.mem_filter.mp hb).2
    rw [hc] at hb'
    exact hn'.2.1 hb'
  · ext h
    simp only [Finset.mem_union, mem_nonredDegrees, bucket23, Finset.mem_filter, mem_mixedDegrees,
      InMixed, hc]
    constructor
    · rintro (⟨hD, hn⟩ | ⟨hD, ho⟩)
      · exact ⟨hD, Or.inl hn⟩
      · exact ⟨hD, Or.inr ho⟩
    · rintro ⟨hD, hn | ho⟩
      · exact Or.inl ⟨hD, hn⟩
      · exact Or.inr ⟨hD, ho⟩

/-- A mixed bucket is the disjoint union of the unordered nonredundant
bucket and the (2,3) bucket indexed by its first block. -/
theorem mixedDegrees_partition (g : Vertex → ℕ) (D : Finset ℕ) {A B : Block} {o : Vertex}
    (hv : ValidBlockPair A B o) :
    Disjoint (bucket22 g D {A, B}) (bucket23 g D A) ∧
      bucket22 g D {A, B} ∪ bucket23 g D A = mixedDegrees g D A B o := by
  rw [bucket22_eq_nonredDegrees g D hv]
  exact nonredDegrees_partition g D (block_compl_eq_insert hv)

theorem bucket22_card_add_bucket23_card (g : Vertex → ℕ) (D : Finset ℕ) {A B : Block} {o : Vertex}
    (hv : ValidBlockPair A B o) :
    (bucket22 g D {A, B}).card + (bucket23 g D A).card = (mixedDegrees g D A B o).card := by
  obtain ⟨hdis, hu⟩ := mixedDegrees_partition g D hv
  exact (Finset.card_union_of_disjoint hdis).symm.trans (congrArg Finset.card hu)

theorem edgeMatch_valid : ∀ i : Vertex, ValidBlockPair (edge i) (edge (i + 2)) (i + 4) := by decide

theorem diagonalMatch_valid :
    ∀ i : Vertex, ValidBlockPair (diagonal i) (diagonal (i + 4)) (i + 3) := by decide

theorem unmatched_valid :
    ∀ i : Vertex, ValidBlockPair (edge i) (diagonal (i + 2)) (i + 3) := by decide

section Bounds

variable {g : Vertex → ℕ} (hg : ∀ i, 0 < g i) (hc : HasConductor (AddSubmonoid.closure (Set.range g)))

noncomputable abbrev disconnectedDegrees (g : Vertex → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) : Finset ℕ :=
  (finite_disconnected_degrees g hc).toFinset

include hg in
/-- Combine the ten matched mixed buckets and the five unmatched
nonredundant buckets with the five pure charges. -/
theorem presentationNumber_le_of_cyclic_bucket_bounds (matched rest : ℕ)
    (he : ∀ i, (mixedDegrees g (disconnectedDegrees g hc) (edge i) (edge (i + 2)) (i + 4)).card ≤ matched)
    (hd : ∀ i, (mixedDegrees g (disconnectedDegrees g hc) (diagonal i) (diagonal (i + 4)) (i + 3)).card ≤ matched)
    (hr : ∀ i, (nonredDegrees g (disconnectedDegrees g hc) (edge i) (diagonal (i + 2)) (i + 3)).card ≤ rest) :
    presentationNumber g ≤ 5 + 10 * matched + 5 * rest := by
  have hsum := Partitions.sum_mixed_buckets (fun p ↦ (bucket22 g (disconnectedDegrees g hc) p).card)
    (fun A ↦ (bucket23 g (disconnectedDegrees g hc) A).card) matched rest
    (fun i ↦ (bucket22_card_add_bucket23_card g (disconnectedDegrees g hc) (edgeMatch_valid i)).le.trans (he i))
    (fun i ↦ (bucket22_card_add_bucket23_card g (disconnectedDegrees g hc) (diagonalMatch_valid i)).le.trans (hd i))
    (fun i ↦ (congrArg Finset.card (bucket22_eq_nonredDegrees g (disconnectedDegrees g hc) (unmatched_valid i))).le.trans (hr i))
  have hbase : presentationNumber g ≤
      5 + (∑ p ∈ splits, (bucket22 g (disconnectedDegrees g hc) p).card) + ∑ A ∈ pairs, (bucket23 g (disconnectedDegrees g hc) A).card :=
    pure_five_accounting hg hc
  omega

include hg in
/-- A bound of `5 * t^2` on each actual mixed bucket gives the quadratic
presentation bound. An unmatched nonredundant bucket is a subset of its mixed bucket. -/
theorem presentationNumber_le_quadratic_of_mixed_bounds (t : ℕ)
    (hloc : ∀ (A B : Block) (o : Vertex), ValidBlockPair A B o →
      (mixedDegrees g (disconnectedDegrees g hc) A B o).card ≤ 5 * t ^ 2) :
    presentationNumber g ≤ 5 + 75 * t ^ 2 := by
  have hbound := presentationNumber_le_of_cyclic_bucket_bounds (hg := hg) (hc := hc)
    (5 * t ^ 2) (5 * t ^ 2)
    (fun i ↦ hloc _ _ _ (edgeMatch_valid i))
    (fun i ↦ hloc _ _ _ (diagonalMatch_valid i))
    (fun i ↦ (Finset.card_le_card (nonredDegrees_subset_mixedDegrees g (disconnectedDegrees g hc)
      (edge i) (diagonal (i + 2)) (i + 3))).trans (hloc _ _ _ (unmatched_valid i)))
  omega

include hg in
/-- Four degrees per matched mixed bucket and three per unmatched
nonredundant bucket give a presentation with at most sixty relations. -/
theorem presentationNumber_le_sixty_of_bucket_bounds
    (he : ∀ i, (mixedDegrees g (disconnectedDegrees g hc) (edge i) (edge (i + 2)) (i + 4)).card ≤ 4)
    (hd : ∀ i, (mixedDegrees g (disconnectedDegrees g hc) (diagonal i) (diagonal (i + 4)) (i + 3)).card ≤ 4)
    (hr : ∀ i, (nonredDegrees g (disconnectedDegrees g hc) (edge i) (diagonal (i + 2)) (i + 3)).card ≤ 3) :
    presentationNumber g ≤ 60 :=
  presentationNumber_le_of_cyclic_bucket_bounds (hg := hg) (hc := hc) 4 3 he hd hr

end Bounds

end Bresinsky
