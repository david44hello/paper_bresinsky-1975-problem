/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Order.MinMax

/-!
# The four-row obstruction in Proposition M3

Positions are zero-based. A row order maps a position to its row label.
Both orders act on the same four labels and the same four coordinate functions.
`permutation_obstruction` uses the identity A-order of the paper.

The semigroup argument must supply the two instances of `Rules` for four
distinct rows of a single pseudo-Frobenius color. This file starts at those
instances. All phase choices and the comparison of the two second positions
are internal to the order proof.
-/

@[expose] public section

namespace Bresinsky.BothSides

abbrev Row := Fin 4
abbrev RowOrder := Equiv.Perm Row

/-- Read the same four labels from the opposite end. -/
def backwards (o : RowOrder) : RowOrder := Fin.revPerm.trans o

@[simp] theorem backwards_backwards (o : RowOrder) : backwards (backwards o) = o := by
  apply Equiv.ext
  intro i
  change o (i.rev.rev) = o i
  rw [Fin.rev_rev]

variable {α : Type*} [LinearOrder α]

/-- One source coordinate and its two targets. A drop among the first three
positions bounds both targets at each earlier position, including the pivot.
A rise bounds both targets at every strictly later position. -/
structure Front (o : RowOrder) (X Y Z : Row → α) : Prop where
  distinct (i j : Row) : i < j → j < 3 → X (o i) ≠ X (o j)
  bwd (r i j : Row) : r ≤ i → i < j → j < 3 → X (o j) < X (o i) →
    Y (o r) < X (o i) ∧ Z (o r) < X (o i)
  fwd (i j k : Row) : i < j → j < k → X (o i) < X (o j) →
    Y (o k) < X (o j) ∧ Z (o k) < X (o j)

/-- In the reversed order, `bwd` reads as Rev-Fwd and `fwd` as Rev-Bwd.
Consequently Q and V require distinct values only on the last three
positions. B uses this same predicate with P and Q exchanged. -/
structure Rules (o : RowOrder) (U P Q V : Row → α) : Prop where
  u : Front o U P V
  p : Front o P U Q
  q : Front (backwards o) Q V P
  v : Front (backwards o) V Q U

variable {o a b : RowOrder} {U P Q V : Row → α}

theorem Rules.exchanged (h : Rules o U P Q V) : Rules o P U V Q :=
  ⟨h.p, h.u, h.v, h.q⟩

theorem Rules.reversed (h : Rules o U P Q V) : Rules (backwards o) Q V U P :=
  ⟨h.q, h.v, by simpa only [backwards_backwards] using h.u,
    by simpa only [backwards_backwards] using h.p⟩

/-- The paper's minus phase is `PhasePlus o P U V Q`. -/
def PhasePlus (o : RowOrder) (U P Q V : Row → α) : Prop :=
  U (o 0) < U (o 1) ∧ P (o 1) < P (o 0) ∧
  Q (o 3) < Q (o 2) ∧ V (o 2) < V (o 3)

theorem PhasePlus.reversed (s : PhasePlus o U P Q V) :
    PhasePlus (backwards o) Q V U P :=
  ⟨s.2.2.1, s.2.2.2, s.1, s.2.1⟩

private theorem no_initial_codrop (h : Rules o U P Q V)
    (hu : U (o 1) < U (o 0)) (hp : P (o 1) < P (o 0)) : False :=
  lt_asymm (h.u.bwd 0 0 1 (by decide) (by decide) (by decide) hu).1
    (h.p.bwd 0 0 1 (by decide) (by decide) (by decide) hp).1

private theorem final_rise (h : Rules o U P Q V) (hu : U (o 0) < U (o 1)) :
    V (o 2) < V (o 3) := by
  rcases lt_or_gt_of_ne (h.v.distinct 0 1 (by decide) (by decide)) with drop | rise
  · have hv := (h.u.fwd 0 1 2 (by decide) (by decide) hu).2
    exact (lt_asymm hv (h.v.fwd 0 1 2 (by decide) (by decide) drop).2).elim
  · exact rise

private theorem phase_of_initial_rise (h : Rules o U P Q V) (hu : U (o 0) < U (o 1)) :
    PhasePlus o U P Q V := by
  have hv := final_rise h hu
  have noQ : ¬ Q (o 2) < Q (o 3) := fun hq => no_initial_codrop h.reversed hq hv
  have hq : Q (o 3) < Q (o 2) :=
    lt_of_le_of_ne (le_of_not_gt noQ) (h.q.distinct 0 1 (by decide) (by decide))
  refine ⟨hu, ?_, hq, hv⟩
  rcases lt_or_gt_of_ne (h.p.distinct 0 1 (by decide) (by decide)) with rise | drop
  · exact (noQ (final_rise h.exchanged rise)).elim
  · exact drop

/-- The four endpoint comparisons are locked by a single initial comparison. -/
theorem phase_lock (h : Rules o U P Q V) :
    PhasePlus o U P Q V ∨ PhasePlus o P U V Q := by
  rcases lt_or_gt_of_ne (h.u.distinct 0 1 (by decide) (by decide)) with rise | drop
  · exact Or.inl (phase_of_initial_rise h rise)
  · apply Or.inr
    apply phase_of_initial_rise h.exchanged
    rcases lt_or_gt_of_ne (h.p.distinct 0 1 (by decide) (by decide)) with hp | hp
    · exact hp
    · exact (no_initial_codrop h drop hp).elim

/-- The bounds in Step 2(1–2), stated once for use in either order. -/
structure Bounds (o : RowOrder) (U P Q V : Row → α) : Prop where
  early (i : Row) : i < 2 → P (o i) < Q (o 2) ∧ V (o i) < Q (o 2)
  late (i : Row) : 1 < i → P (o i) < U (o 1) ∧ V (o i) < U (o 1)
  atFirst : U (o 0) < P (o 0) ∧ Q (o 0) < P (o 0)
  atLast : Q (o 3) < V (o 3) ∧ U (o 3) < V (o 3)
  last_lt_second : Q (o 3) < Q (o 1)

private theorem phase_bounds (h : Rules o U P Q V) (s : PhasePlus o U P Q V) :
    Bounds o U P Q V := by
  have last := h.v.bwd 0 0 1 (by decide) (by decide) (by decide) s.2.2.2
  refine ⟨?_, ?_, h.p.bwd 0 0 1 (by decide) (by decide) (by decide) s.2.1, last, ?_⟩
  · intro i hi
    have small : ∀ j : Fin 4, j < 2 → j = 0 ∨ j = 1 := by decide
    have cases_i := small i hi
    rcases cases_i with rfl | rfl
    · exact (h.q.fwd 0 1 3 (by decide) (by decide) s.2.2.1).symm
    · exact (h.q.fwd 0 1 2 (by decide) (by decide) s.2.2.1).symm
  · intro i hi
    exact h.u.fwd 0 1 i (by decide) hi s.1
  · rcases lt_or_gt_of_ne (h.q.distinct 0 2 (by decide) (by decide)) with good | bad
    · exact good
    · exact (lt_asymm last.1 (h.q.bwd 0 0 2 (by decide) (by decide) (by decide) bad).1).elim

private theorem Bounds.bounded (c : Bounds o U P Q V) (x : Row) :
    P x < max (U (o 1)) (Q (o 2)) ∧ V x < max (U (o 1)) (Q (o 2)) := by
  obtain ⟨i, rfl⟩ := o.surjective x
  by_cases hi : i < 2
  · obtain ⟨hp, hv⟩ := c.early i hi
    exact ⟨hp.trans_le (le_max_right _ _), hv.trans_le (le_max_right _ _)⟩
  · have late_pos : ∀ j : Fin 4, ¬ j < 2 → 1 < j := by decide
    obtain ⟨hp, hv⟩ := c.late i (late_pos i hi)
    exact ⟨hp.trans_le (le_max_left _ _), hv.trans_le (le_max_left _ _)⟩

private theorem positions (o : RowOrder) (x : Row) :
    x = o 0 ∨ x = o 1 ∨ x = o 2 ∨ x = o 3 := by
  obtain ⟨i, rfl⟩ := o.surjective x
  simp only [Equiv.apply_eq_iff_eq]
  have four : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  exact four i

private theorem first_two (o : RowOrder) {x : Row} (h₂ : x ≠ o 2) (h₃ : x ≠ o 3) :
    x = o 0 ∨ x = o 1 := by
  rcases positions o x with e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exact (h₂ e).elim
  · exact (h₃ e).elim

private theorem Bounds.early_lt (c : Bounds o U P Q V) {x : Row}
    (h₂ : x ≠ o 2) (h₃ : x ≠ o 3) : P x < Q (o 2) := by
  rcases first_two o h₂ h₃ with e | e
  · rw [e]
    exact (c.early 0 (by decide)).1
  · rw [e]
    exact (c.early 1 (by decide)).1

/-- Once both phases are positive, the larger second U bounds every P, Q
and V. This forces the last rows to agree, leaving only the comparison of
the third rows. -/
theorem normalized_obstruction (ha : Rules a U P Q V) (hb : Rules b U Q P V)
    (sa : PhasePlus a U P Q V) (sb : PhasePlus b U Q P V)
    (lead : U (b 1) ≤ U (a 1)) : False := by
  have ca := phase_bounds ha sa
  have cb := phase_bounds hb sb

  -- Global dominance. Whichever of the two pivots is larger must lie below U₂.
  have hp := (ca.bounded (b 2)).1
  have hq : Q (a 2) < max (U (a 1)) (P (b 2)) :=
    (cb.bounded (a 2)).1.trans_le (max_le_max lead le_rfl)
  have pivots : P (b 2) < U (a 1) ∧ Q (a 2) < U (a 1) := by
    rcases le_total (P (b 2)) (Q (a 2)) with pq | qp
    · have q := (lt_max_iff.mp hq).resolve_right (not_lt_of_ge pq)
      exact ⟨pq.trans_lt q, q⟩
    · have p := (lt_max_iff.mp hp).resolve_right (not_lt_of_ge qp)
      exact ⟨p, qp.trans_lt p⟩
  have allP (x : Row) : P x < U (a 1) :=
    (ca.bounded x).1.trans_le (max_le le_rfl pivots.2.le)
  have allQ (x : Row) : Q x < U (a 1) :=
    (cb.bounded x).1.trans_le (max_le lead pivots.1.le)
  have allV (x : Row) : V x < U (a 1) :=
    (ca.bounded x).2.trans_le (max_le le_rfl pivots.2.le)

  -- P₂ is smaller than its two A-neighbors. A-Bwd excludes a drop to P₃.
  have min23 : P (a 1) < P (a 2) := by
    rcases lt_or_gt_of_ne (ha.p.distinct 1 2 (by decide) (by decide)) with rise | drop
    · exact rise
    · exact (lt_asymm (allP (a 1))
        (ha.p.bwd 1 1 2 (by decide) (by decide) (by decide) drop).1).elim

  -- The second A-row has too large a U to occupy either B-endpoint.
  have middle : a 1 = b 1 ∨ a 1 = b 2 := by
    rcases positions b (a 1) with e | e | e | e
    · exact ((cb.atFirst.1.trans (allQ (b 0))).ne (congrArg U e.symm)).elim
    · exact Or.inl e
    · exact Or.inr e
    · exact ((cb.atLast.2.trans (allV (b 3))).ne (congrArg U e.symm)).elim
  have below : P (b 3) < P (a 1) := by
    rcases middle with e | e
    · rw [e]
      exact cb.last_lt_second
    · rw [e]
      exact sb.2.2.1
  have last : b 3 = a 3 := by
    rcases positions a (b 3) with e | e | e | e
    · rw [e] at below
      exact (lt_asymm below sa.2.1).elim
    · exact (below.ne (congrArg P e)).elim
    · rw [e] at below
      exact (lt_asymm below min23).elim
    · exact e

  -- If the thirds agree, the seconds and firsts agree too. At the common
  -- first row the two backward rules compare P and Q in opposite directions.
  by_cases third : a 2 = b 2
  · have second : a 1 = b 1 := middle.resolve_right (by
      rw [← third]
      exact a.injective.ne (by decide))
    have sameFirst : a 0 = b 0 :=
      (first_two b (x := a 0)
        (by rw [← third]; exact a.injective.ne (by decide))
        (by rw [last]; exact a.injective.ne (by decide))).resolve_right
        (by rw [← second]; exact a.injective.ne (by decide))
    have opposite := cb.atFirst.2
    rw [← sameFirst] at opposite
    exact lt_asymm ca.atFirst.2 opposite
  · -- Each third occurs among the other order's first two positions.
    -- Thus each pivot would have to be strictly below the other.
    have qp := cb.early_lt third (by rw [last]; exact a.injective.ne (by decide))
    have pq := ca.early_lt (x := b 2) (fun e => third e.symm)
      (by rw [← last]; exact b.injective.ne (by decide : (2 : Row) ≠ 3))
    exact lt_asymm qp pq

private theorem positive_orders (ha : Rules a U P Q V) (hb : Rules b U Q P V)
    (sa : PhasePlus a U P Q V) (sb : PhasePlus b U Q P V) : False := by
  -- ι₃ exchanges the orders and P,Q, putting the larger second U in A.
  rcases le_total (U (b 1)) (U (a 1)) with lead | lead
  · exact normalized_obstruction ha hb sa sb lead
  · exact normalized_obstruction hb ha sb sa lead

private theorem positive_left (ha : Rules a U P Q V) (hb : Rules b U Q P V)
    (sa : PhasePlus a U P Q V) : False := by
  rcases phase_lock hb with sb | sb
  · exact positive_orders ha hb sa sb
  · -- ι₁ reverses A, preserving its phase and exchanging B's leading columns.
    exact positive_orders ha.reversed hb.exchanged sa.reversed sb

/-- The full finite obstruction for arbitrary A- and B-orders. -/
theorem fourRow_obstruction (ha : Rules a U P Q V) (hb : Rules b U Q P V) : False := by
  rcases phase_lock ha with sa | sa
  · exact positive_left ha hb sa
  · -- ι₂ reverses B and exchanges A's leading columns.
    exact positive_left ha.exchanged hb.reversed sa

/-- Proposition M3 in the paper's row labels, with B given by a permutation. -/
theorem permutation_obstruction (τ : RowOrder)
    (ha : Rules (Equiv.refl Row) U P Q V) (hb : Rules τ U Q P V) : False :=
  fourRow_obstruction ha hb

end Bresinsky.BothSides
