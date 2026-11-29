/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

/-!
# Labeled positive supports of five-generator RF matrices

A pattern records the columns with positive entries in each row. The diagonal
is excluded. The enumeration for Moscariello's Remark 17 takes two of the four
off-diagonal columns independently in each row and tests the five column counts.
Lemma 13 is proved separately by counting fibers of the row-support function.
-/

public section

namespace Bresinsky.RFPatterns

abbrev Label := Fin 5
abbrev Mask := Finset Label
abbrev Pattern := Label → Mask

@[expose] def columnRows (A : Pattern) (j : Label) : Finset Label :=
  Finset.univ.filter fun i => j ∈ A i

structure Legal (A : Pattern) : Prop where
  noDiagonal (i : Label) : i ∉ A i
  row_card (i : Label) : (A i).card = 2
  column_card (j : Label) : (columnRows A j).card = 2

/-- Read the positive support directly from an integer RF matrix. -/
@[expose] def positiveSupport (M : Label → Label → ℤ) : Pattern :=
  fun i => Finset.univ.filter fun j => 0 < M i j

@[simp] theorem mem_positiveSupport (M : Label → Label → ℤ) (i j : Label) :
    j ∈ positiveSupport M i ↔ 0 < M i j := by simp [positiveSupport]

theorem legal_positiveSupport_iff (M : Label → Label → ℤ) :
    Legal (positiveSupport M) ↔
      (∀ i, M i i ≤ 0) ∧
      (∀ i, (Finset.univ.filter (fun j => 0 < M i j)).card = 2) ∧
      (∀ j, (Finset.univ.filter (fun i => 0 < M i j)).card = 2) := by
  constructor
  · intro h
    exact ⟨fun i => le_of_not_gt (fun hi => h.noDiagonal i ((mem_positiveSupport M i i).mpr hi)),
      h.row_card, fun j => by simpa only [columnRows, mem_positiveSupport] using h.column_card j⟩
  · rintro ⟨hd, hr, hc⟩
    exact ⟨fun i hi => (not_lt_of_ge (hd i)) ((mem_positiveSupport M i i).mp hi),
      hr, fun j => by simpa only [columnRows, mem_positiveSupport] using hc j⟩

@[expose] def rowMasks (i : Label) : Finset Mask := (Finset.univ.erase i).powersetCard 2

theorem mem_rowMasks {i : Label} {s : Mask} : s ∈ rowMasks i ↔ i ∉ s ∧ s.card = 2 := by
  rw [rowMasks, Finset.mem_powersetCard]
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨fun hi => (Finset.notMem_erase i Finset.univ) (h hi), hs⟩
  · rintro ⟨hi, hs⟩
    exact ⟨fun j hj => Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hj), Finset.mem_univ j⟩, hs⟩

theorem card_rowMasks (i : Label) : (rowMasks i).card = 6 := by
  rw [rowMasks, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i)]
    <;> decide

private abbrev Tail := Mask × Mask × Mask × Mask

private def tails : Finset Tail :=
  (rowMasks 1).product ((rowMasks 2).product ((rowMasks 3).product (rowMasks 4)))

private def rows (a : Mask) (t : Tail) : Pattern :=
  ![a, t.1, t.2.1, t.2.2.1, t.2.2.2]

private def labelRows : (Σ _ : Mask, Tail) ↪ Pattern where
  toFun x := rows x.1 x.2
  inj' := by
    rintro ⟨a, t⟩ ⟨b, u⟩ he
    have hab : a = b := congrFun he 0
    have htu : t = u := Prod.ext (congrFun he 1)
      (Prod.ext (congrFun he 2) (Prod.ext (congrFun he 3) (congrFun he 4)))
    cases hab
    cases htu
    rfl

private def completions (a : Mask) : Finset Tail :=
  tails.filter fun t => ∀ j : Label, (columnRows (rows a t) j).card = 2

/-- The finite set of labeled patterns, retaining the original row and column indices. -/
def legalPatterns : Finset Pattern := ((rowMasks 0).sigma completions).map labelRows

@[simp] theorem mem_legalPatterns (A : Pattern) : A ∈ legalPatterns ↔ Legal A := by
  change A ∈ ((rowMasks 0).sigma completions).map labelRows ↔ Legal A
  constructor
  · intro h
    obtain ⟨⟨a, t⟩, ht, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨h0, htail⟩ := Finset.mem_sigma.mp ht
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp htail
    obtain ⟨h1, h234⟩ := Finset.mem_product.mp hm
    obtain ⟨h2, h34⟩ := Finset.mem_product.mp h234
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
    have valid (i : Label) : rows a t i ∈ rowMasks i := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    exact ⟨fun i => (mem_rowMasks.mp (valid i)).1,
      fun i => (mem_rowMasks.mp (valid i)).2, hc⟩
  · intro h
    let t : Tail := (A 1, A 2, A 3, A 4)
    have he : rows (A 0) t = A := by funext i; fin_cases i <;> rfl
    have hm (i : Label) : A i ∈ rowMasks i := mem_rowMasks.mpr ⟨h.noDiagonal i, h.row_card i⟩
    have ht : t ∈ tails := Finset.mem_product.mpr ⟨hm 1, Finset.mem_product.mpr
      ⟨hm 2, Finset.mem_product.mpr ⟨hm 3, hm 4⟩⟩⟩
    refine Finset.mem_map.mpr ⟨⟨A 0, t⟩, Finset.mem_sigma.mpr ⟨hm 0, ?_⟩, he⟩
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    intro j
    change (columnRows (rows (A 0) t) j).card = 2
    rw [he]
    exact h.column_card j

-- Each of the six closed checks filters the 6^4 possible remaining rows.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem card_completions (a : Mask) (ha : a ∈ rowMasks 0) :
    (completions a).card = 36 := by
  have choices : rowMasks 0 =
      ({{1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset Mask) := by decide
  rw [choices] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Remark 17, with all five row labels and all five column labels fixed. -/
theorem card_legalPatterns : legalPatterns.card = 216 := by
  rw [legalPatterns, Finset.card_map, Finset.card_sigma, Finset.sum_const_nat card_completions,
    card_rowMasks]

theorem card_le_216 (s : Finset Pattern) (hs : ∀ A ∈ s, Legal A) : s.card ≤ 216 := by
  have hincl : s ⊆ legalPatterns := fun A hA => (mem_legalPatterns A).mpr (hs A hA)
  exact (Finset.card_le_card hincl).trans card_legalPatterns.le

/-- If every two overlapping rows had equal supports, the fiber of each
support would consist of the two rows through any of its columns. Summing
these fiber sizes would give an even number of rows. -/
private theorem exists_unequal_overlap {A : Pattern} (h : Legal A) :
    ∃ i p j : Label, j ∈ A i ∧ j ∈ A p ∧ A i ≠ A p := by
  classical
  by_contra hn
  have same {i p j : Label} (hi : j ∈ A i) (hp : j ∈ A p) : A i = A p := by
    by_contra hne
    exact hn ⟨i, p, j, hi, hp, hne⟩
  let T := (Finset.univ : Finset Label).image A
  have fiber (s : Mask) (hs : s ∈ T) : (Finset.univ.filter (fun i => A i = s)).card = 2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (A i).card by rw [h.row_card]; decide)
    have heq : Finset.univ.filter (fun p => A p = A i) = columnRows A j := by
      ext p
      simp only [columnRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun e => e.symm ▸ hj, fun hp => same hp hj⟩
    exact (congrArg Finset.card heq).trans (h.column_card j)
  have hall : Finset.univ.filter (fun i => A i ∈ T) = (Finset.univ : Finset Label) := by
    apply Finset.filter_true_of_mem
    exact fun i hi => Finset.mem_image_of_mem A hi
  have total := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Label) T A
  rw [hall, Finset.sum_const_nat fiber] at total
  have hfive : (Finset.univ : Finset Label).card = 5 := by decide
  omega

private theorem other_column {s : Mask} {j : Label} (hs : s.card = 2) (hj : j ∈ s) :
    ∃ k, j ≠ k ∧ s = {j, k} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact ⟨b, hab, rfl⟩
  · obtain rfl := Finset.mem_singleton.mp h
    exact ⟨a, hab.symm, Finset.pair_comm _ _⟩

/-- Lemma 13 with the two other positive columns named explicitly. -/
theorem exists_singleton_overlap {A : Pattern} (h : Legal A) :
    ∃ i p j k q : Label, i ≠ p ∧ j ≠ k ∧ j ≠ q ∧ k ≠ q ∧
      A i = {j, k} ∧ A p = {j, q} ∧ A i ∩ A p = {j} := by
  obtain ⟨i, p, j, hi, hp, hdiff⟩ := exists_unequal_overlap h
  obtain ⟨k, hjk, hik⟩ := other_column (h.row_card i) hi
  obtain ⟨q, hjq, hpq⟩ := other_column (h.row_card p) hp
  have hkq : k ≠ q := fun he => hdiff (by rw [hik, hpq, he])
  refine ⟨i, p, j, k, q, fun he => hdiff (congrArg A he), hjk, hjq, hkq, hik, hpq, ?_⟩
  rw [hik, hpq]
  ext a
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ha | ha, hb⟩
    · exact ha
    · exact hb.resolve_right (fun he => hkq (ha.symm.trans he))
  · exact fun he => ⟨Or.inl he, Or.inl he⟩

end Bresinsky.RFPatterns
