/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.RFGood
public import Bresinsky.RFRows
public import Bresinsky.RFPatterns
public import Bresinsky.RFComparison
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Balance of bad row-factorization matrices

An RF matrix for f and one for F-f have disjoint positive entries after
transposing the second matrix. In each column of the first matrix, at least
two of the four off-diagonal positions are therefore unavailable. Every row
has at least two positive entries. Counting the same entries by rows and by
columns forces two in each.
-/

@[expose] public section

namespace Bresinsky.RFBalance

def pattern (A : RFRows.Matrix) : RFPatterns.Pattern := fun i => factorSupport (A i)

private theorem row_col_total (A : RFRows.Matrix) :
    (∑ i, (pattern A i).card) = ∑ j, (RFPatterns.columnRows (pattern A) j).card := by
  classical
  simp only [RFPatterns.columnRows, pattern, factorSupport, Finset.card_filter,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact Finset.sum_comm

/-- Column j of P and row j of Q occupy disjoint subsets of the same
four off-diagonal labels. -/
private theorem column_le_two (P Q : RFPatterns.Pattern)
    (diagP : ∀ i, i ∉ P i) (diagQ : ∀ j, j ∉ Q j)
    (largeQ : ∀ j, 2 ≤ (Q j).card) (cross : ∀ i j, j ∈ P i → i ∉ Q j)
    (j : Fin 5) : (RFPatterns.columnRows P j).card ≤ 2 := by
  classical
  have entry {i : Fin 5} (hi : i ∈ RFPatterns.columnRows P j) : j ∈ P i := by
    simpa only [RFPatterns.columnRows, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have disj : Disjoint (RFPatterns.columnRows P j) (Q j) :=
    Finset.disjoint_left.mpr fun i hi => cross i j (entry hi)
  have sub : RFPatterns.columnRows P j ∪ Q j ⊆ Finset.univ.erase j := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
    intro he
    subst i
    rcases Finset.mem_union.mp hi with h | h
    · exact diagP j (entry h)
    · exact diagQ j h
  have cap := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin] at cap
  have lo := largeQ j
  omega

/-- If the column counts are at most the corresponding row counts and the
totals agree, discarding all labels except i gives the reverse inequality. -/
private theorem row_le_col {row col : Fin 5 → ℕ} (le : ∀ j, col j ≤ row j)
    (total : (∑ j, row j) = ∑ j, col j) (i : Fin 5) : row i ≤ col i := by
  have rest : (∑ j ∈ Finset.univ.erase i, col j) ≤ ∑ j ∈ Finset.univ.erase i, row j :=
    Finset.sum_le_sum fun j _ => le j
  have hr := Finset.sum_erase_add Finset.univ row (Finset.mem_univ i)
  have hc := Finset.sum_erase_add Finset.univ col (Finset.mem_univ i)
  omega

/-- The positive supports of any chosen RF matrix for a bad PF number
form a legal labeled pattern. -/
theorem legal_of_bad (g : Fin 5 → ℕ) (hg : ∀ i, 0 < g i) {F f : ℤ}
    (gap : ¬ IntMem (RFGood.semigroup g) F)
    (pf : IsPseudoFrobenius (RFGood.semigroup g) f)
    (refpf : IsPseudoFrobenius (RFGood.semigroup g) (F-f))
    (bad : ¬ RFGood.Good g F f) {A : RFRows.Matrix} (hA : RFRows.Represents g f A) :
    RFPatterns.Legal (pattern A) := by
  obtain ⟨B, hB⟩ := RFRows.exists_matrix g hg refpf
  have diagA (i : Fin 5) : i ∉ pattern A i := RFRows.diagonal_absent g pf.1 (hA i)
  have diagB (j : Fin 5) : j ∉ pattern B j := RFRows.diagonal_absent g refpf.1 (hB j)
  have rowLo (i : Fin 5) : 2 ≤ (pattern A i).card :=
    RFRows.two_le_row g pf.1 (fun hp => bad (Or.inl hp)) (hA i)
  have refLo (j : Fin 5) : 2 ≤ (pattern B j).card :=
    RFRows.two_le_row g refpf.1 (fun hp => bad (Or.inr hp)) (hB j)
  have cross (i j : Fin 5) (hi : j ∈ pattern A i) : i ∉ pattern B j :=
    RFRows.cross_exclusion g gap (hA i) (hB j) hi
  have colHi := column_le_two (pattern A) (pattern B) diagA diagB refLo cross
  have reverseLe (i : Fin 5) : (pattern A i).card ≤ (RFPatterns.columnRows (pattern A) i).card :=
    row_le_col (row := fun j => (pattern A j).card)
      (col := fun j => (RFPatterns.columnRows (pattern A) j).card)
      (fun j => (colHi j).trans (rowLo j)) (row_col_total A) i
  exact ⟨diagA, fun i => le_antisymm ((reverseLe i).trans (colHi i)) (rowLo i),
    fun j => le_antisymm (colHi j) ((rowLo j).trans (reverseLe j))⟩

/-- Insert any factorization of f+gᵢ into row i of a representing matrix.
Legality of the resulting matrix supplies both conditions in BadRows. -/
theorem all_bad_rows (g : Fin 5 → ℕ) (hg : ∀ i, 0 < g i) {F f : ℤ}
    (gap : ¬ IntMem (RFGood.semigroup g) F)
    (pf : IsPseudoFrobenius (RFGood.semigroup g) f)
    (refpf : IsPseudoFrobenius (RFGood.semigroup g) (F-f))
    (bad : ¬ RFGood.Good g F f) : RFComparison.BadRows g f := by
  obtain ⟨A, hA⟩ := RFRows.exists_matrix g hg pf
  intro i x hx
  let A' : RFRows.Matrix := fun j => if j = i then x else A j
  have hA' : RFRows.Represents g f A' := by
    intro j
    by_cases he : j = i
    · subst j
      simpa only [A', if_pos rfl] using (show RFRows.Row g f i x from hx)
    · simpa only [A', if_neg he] using hA j
  have legal := legal_of_bad g hg gap pf refpf bad hA'
  have card : (factorSupport x).card = 2 := by
    simpa only [pattern, A', if_pos rfl] using legal.row_card i
  have diag : i ∉ factorSupport x := by
    simpa only [pattern, A', if_pos rfl] using legal.noDiagonal i
  have hn : ¬ 0 < x i := fun hp => diag ((mem_factorSupport x i).mpr hp)
  exact ⟨card, by omega⟩

end Bresinsky.RFBalance
