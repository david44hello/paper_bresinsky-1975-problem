/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Antitone
public import Bresinsky.BothSides
public import Bresinsky.MixedFour
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Four-coordinate A rules for the mixed union

The target row contributes a reverse form for its own gap. The two regular
forms being compared evaluate to the same gap, so their difference is zero.
The reverse rules apply this argument after exchanging the first two
generators and reversing the order of the rows.
-/

@[expose] public section

namespace Bresinsky.CrossRules

open StepBounds (Row)
open MixedRules (Coeff SharedForms SideReversal aForm swapRow swapGenerators)
open Antitone (Columns Geometry Opposite reverseForm)

variable {n : Fin 5 → ℕ} {S : AddSubmonoid ℕ}

private theorem multiple_mem {g : ℕ} (hg : g ∈ S) {c : ℤ} (hc : 0 ≤ c) :
    IntMem S (c * (g : ℤ)) := by
  refine ⟨c.toNat * g, ?_, ?_⟩
  · simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem hg c.toNat
  · rw [Int.natCast_mul, show (c.toNat : ℤ) = c by omega]

/-- The negative side generator in the reverse form at x is paid for by
the strict side difference of the regular forms at s and d. -/
theorem threeTerm_mem (hn : ∀ i, n i ∈ S) {z t : Fin 5} {x s d : Row n}
    {wx ws wd : Coeff} {fx fy : ℤ}
    (hx : fx = reverseForm x t z wx) (hs : fy = aForm s z t ws) (hd : fy = aForm d z t wd)
    (h₀ : 0 ≤ (x.a : ℤ) + wx.second + s.a - d.a)
    (h₁ : 0 ≤ (x.b : ℤ) - 1 + s.b + ws.second - d.b - wd.second)
    (hside : wd.side < ws.side) (hfifth : wd.fifth ≤ wx.fifth + ws.fifth) :
    IntMem S fx := by
  have cert : fx =
      ((x.a : ℤ) + wx.second + s.a - d.a) * n 0 +
      ((x.b : ℤ) - 1 + s.b + ws.second - d.b - wd.second) * n 1 +
      ((ws.side : ℤ) - wd.side - 1) * n t + (wx.side : ℤ) * n z +
      ((wx.fifth : ℤ) + ws.fifth - wd.fifth) * n 4 := by
    unfold reverseForm at hx
    unfold aForm at hs hd
    linear_combination hx + hs - hd
  rw [cert]
  refine intMem_add ?_ (multiple_mem (hn 4) (by omega))
  refine intMem_add ?_ (multiple_mem (hn z) (by omega))
  refine intMem_add ?_ (multiple_mem (hn t) (by omega))
  exact intMem_add (multiple_mem (hn 0) h₀) (multiple_mem (hn 1) h₁)

private theorem step (hn : ∀ i, n i ∈ S) {s d : Row n} {z t : Fin 5}
    (cols : Columns z t) {c : Coeff} {f : ℤ} (gap : ¬ IntMem S f)
    (form : f = aForm s z t c) (h : d.a < s.a) : c.second < d.b - s.b := by
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact StepBounds.step_u (hn := hn) (i := s) (j := d)
      (u := ![0, c.second, 0, c.side, c.fifth]) h gap (by
        rw [form, s.left_eq]
        simp [aForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)
  · exact StepBounds.step_p (hn := hn) (i := s) (j := d)
      (p := ![0, c.second, c.side, 0, c.fifth]) h gap (by
        rw [form, s.left_eq]
        simp [aForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)

variable {ι : Type*} [LinearOrder ι] {rows : ι → Row n}

section Cross

variable (hn : ∀ i, n i ∈ S) (ha : StrictAnti (fun i ↦ (rows i).a))
  {z t : Fin 5} (cols : Columns z t) (y : SharedForms S rows z t)
  (anti : SideReversal y.coeff) (x : ι → Coeff) {fx : ℤ} (gap : ¬ IntMem S fx)
  (form : ∀ r, fx = reverseForm (rows r) t z (x r))

include hn ha cols anti gap form

/-- A-Bwd across the two orientations, retaining the fifth coefficient from j. -/
theorem backward_sum_lt {r i j : ι} (hri : r ≤ i) (hij : i < j) (later : ∃ k, j < k)
    (drop : (y.coeff j).fifth < (y.coeff i).fifth) :
    (x r).fifth + (y.coeff j).fifth < (y.coeff i).fifth := by
  have hab : (rows i).a ≤ (rows r).a := ha.antitone hri
  have hstep := step hn (s := rows i) (d := rows j) cols y.gap (y.form i) (ha hij)
  by_contra h
  exact gap (threeTerm_mem hn (form r) (y.form j) (y.form i)
    (by omega) (by omega) ((anti hij later).2 drop) (by omega))

/-- A-Fwd across the two orientations. The step at j pays for the missing
second generator in the target form at k. -/
theorem forward_sum_lt {i j k : ι} (hij : i < j) (hjk : j < k)
    (rise : (y.coeff i).fifth < (y.coeff j).fifth) :
    (x k).fifth + (y.coeff i).fifth < (y.coeff j).fifth := by
  have hab : (rows j).a < (rows i).a := ha hij
  have hstep := step hn (s := rows j) (d := rows k) cols y.gap (y.form j) (ha hjk)
  by_contra h
  exact gap (threeTerm_mem hn (form k) (y.form i) (y.form j)
    (by omega) (by omega) ((anti hij ⟨k, hjk⟩).1 rise) (by omega))

end Cross

/-- A source column, its same-orientation target, and its opposite-orientation target.
The side/fifth equivalences also retain the strict antitonicity needed by U4. -/
structure Front {ι : Type*} [LinearOrder ι] (x y w : ι → Coeff) : Prop where
  opposite {i j : ι} : i < j → (∃ k, j < k) → Opposite (x i) (x j)
  bwd {r i j : ι} : r ≤ i → i < j → (∃ k, j < k) → (x j).fifth < (x i).fifth →
    (y r).fifth < (x i).fifth ∧ (w r).fifth < (x i).fifth
  fwd {i j k : ι} : i < j → j < k → (x i).fifth < (x j).fifth →
    (y k).fifth < (x j).fifth ∧ (w k).fifth < (x j).fifth

structure ARules {ι : Type*} [LinearOrder ι] (u p q v : ι → Coeff) : Prop where
  uFront : Front u p v
  pFront : Front p u q
  qFront : Front (ι := ιᵒᵈ) q v p
  vFront : Front (ι := ιᵒᵈ) v q u

theorem ARules.exchanged {u p q v : ι → Coeff} (h : ARules u p q v) : ARules p u v q :=
  ⟨h.pFront, h.uFront, h.vFront, h.qFront⟩

private theorem lt_of_sum_lt {a b c : ℕ} (h : a + b < c) : a < c :=
  lt_of_le_of_lt (Nat.le_add_right a b) h

private theorem front_of_forms (hn : ∀ i, n i ∈ S) (ha : StrictAnti (fun i ↦ (rows i).a))
    (pos : ∀ i, 0 < (rows i).a) {z t : Fin 5} (cols : Columns z t)
    (x : SharedForms S rows z t) (y : SharedForms S rows t z)
    (w : ι → Coeff) {fw : ℤ} (gap : ¬ IntMem S fw)
    (form : ∀ r, fw = reverseForm (rows r) t z (w r))
    (opp : ∀ ⦃i j : ι⦄, i < j → (∃ k, j < k) → Opposite (x.coeff i) (x.coeff j)) :
    Front x.coeff y.coeff w := by
  have anti : SideReversal x.coeff := by
    intro i j hij later
    exact ⟨(opp hij later).rise_iff.mp, (opp hij later).drop_iff.mp⟩
  constructor
  · intro i j hij later
    exact opp hij later
  · intro r i j hri hij later drop
    exact ⟨lt_of_sum_lt (MixedRules.backward_sum_lt hn ha pos cols y x anti hri hij later drop),
      lt_of_sum_lt (backward_sum_lt hn ha cols x anti w gap form hri hij later drop)⟩
  · intro i j k hij hjk rise
    exact ⟨lt_of_sum_lt (MixedRules.forward_sum_lt hn ha pos cols y x anti hij hjk rise),
      lt_of_sum_lt (forward_sum_lt hn ha cols x anti w gap form hij hjk rise)⟩

private theorem swapped_columns {z t : Fin 5} (h : Columns z t) : Columns t z :=
  h.elim (fun e => Or.inr ⟨e.2, e.1⟩) (fun e => Or.inl ⟨e.2, e.1⟩)

private theorem regular_front (hn : ∀ i, n i ∈ S) (geo : ∀ i, Geometry (rows i))
    (ha : StrictAnti (fun i ↦ (rows i).a)) {z t : Fin 5} (cols : Columns z t)
    (x : SharedForms S rows z t) (y : SharedForms S rows t z)
    (w : SharedForms S (fun i ↦ swapRow (rows i)) t z) : Front x.coeff y.coeff w.coeff := by
  apply front_of_forms hn ha (fun i => (geo i).a_pos) cols x y w.coeff w.gap
  · intro i
    exact (w.form i).trans (Antitone.swap_aForm (rows i) (swapped_columns cols) _)
  · intro i j hij later
    exact Antitone.forward_strict hn geo ha cols x hij later

private theorem swapped_reverseForm (r : Row n) {z t : Fin 5} (cols : Columns z t) (c : Coeff) :
    reverseForm (swapRow r) z t c = aForm r z t c := by
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [reverseForm, swapRow, swapGenerators, aForm] <;> ring

private theorem reverse_front (hn : ∀ i, n i ∈ S) (geo : ∀ i, Geometry (rows i))
    (hb : StrictMono (fun i ↦ (rows i).b)) {z t : Fin 5} (cols : Columns z t)
    (x : SharedForms S (fun i ↦ swapRow (rows i)) z t)
    (y : SharedForms S (fun i ↦ swapRow (rows i)) t z) (w : SharedForms S rows t z) :
    Front (ι := ιᵒᵈ) x.coeff y.coeff w.coeff := by
  have hn' (i : Fin 5) : swapGenerators n i ∈ S := by
    unfold swapGenerators
    split
    · exact hn 1
    · split <;> exact hn _
  apply front_of_forms (ι := ιᵒᵈ) (rows := fun i ↦ swapRow (rows i))
    hn' (fun _ _ h => hb h) (fun i => (geo i).b_pos) cols x y w.coeff w.gap
  · intro i
    exact (w.form i).trans (swapped_reverseForm (rows i) (swapped_columns cols) _).symm
  · intro i j hij earlier
    have h := Antitone.reverse_strict hn geo hb cols x.coeff x.gap
      (fun l => (x.form l).trans (Antitone.swap_aForm (rows l) cols _))
      (j := j) (k := i) hij earlier
    exact ⟨h.fifth_ne.symm, h.side_ne.symm, h.drop_iff, h.rise_iff⟩

/-- All four A rules from the sorted mixed rows and their four shared gaps.
The common value is shared within each column. -/
theorem aRules (hn : ∀ i, n i ∈ S) (geo : ∀ i, Geometry (rows i))
    (ha : StrictAnti (fun i ↦ (rows i).a)) (hb : StrictMono (fun i ↦ (rows i).b))
    (u : SharedForms S rows 2 3) (p : SharedForms S rows 3 2)
    (q : SharedForms S (fun i ↦ swapRow (rows i)) 2 3)
    (v : SharedForms S (fun i ↦ swapRow (rows i)) 3 2) :
    ARules u.coeff p.coeff q.coeff v.coeff :=
  ⟨regular_front hn geo ha (Or.inl ⟨rfl, rfl⟩) u p v,
   regular_front hn geo ha (Or.inr ⟨rfl, rfl⟩) p u q,
   reverse_front hn geo hb (Or.inl ⟨rfl, rfl⟩) q v p,
   reverse_front hn geo hb (Or.inr ⟨rfl, rfl⟩) v q u⟩

abbrev fifth {ι : Type*} (c : ι → Coeff) (i : ι) : ℕ := (c i).fifth

private theorem front4 (o : BothSides.RowOrder) {x y w : Fin 4 → Coeff}
    (h : Front (x ∘ o) (y ∘ o) (w ∘ o)) :
    BothSides.Front o (fifth x) (fifth y) (fifth w) := by
  constructor
  · intro i j hij hj
    exact (h.opposite hij ⟨3, hj⟩).fifth_ne
  · intro r i j hri hij hj drop
    exact h.bwd hri hij ⟨3, hj⟩ drop
  · intro i j k hij hjk rise
    exact h.fwd hij hjk rise

private theorem reverseFront4 (o : BothSides.RowOrder) {x y w : Fin 4 → Coeff}
    (h : Front (ι := (Fin 4)ᵒᵈ) (x ∘ o) (y ∘ o) (w ∘ o)) :
    BothSides.Front (BothSides.backwards o) (fifth x) (fifth y) (fifth w) := by
  constructor
  · intro i j hij hj
    exact (h.opposite (i := i.rev) (j := j.rev) (Fin.rev_lt_rev.mpr hij)
      ⟨(3 : Fin 4).rev, Fin.rev_lt_rev.mpr hj⟩).fifth_ne
  · intro r i j hri hij hj drop
    exact h.bwd (r := r.rev) (i := i.rev) (j := j.rev) (Fin.rev_le_rev.mpr hri)
      (Fin.rev_lt_rev.mpr hij) ⟨(3 : Fin 4).rev, Fin.rev_lt_rev.mpr hj⟩ drop
  · intro i j k hij hjk rise
    exact h.fwd (i := i.rev) (j := j.rev) (k := k.rev)
      (Fin.rev_lt_rev.mpr hij) (Fin.rev_lt_rev.mpr hjk) rise

/-- Read the positional rules on four row labels in any requested order. -/
theorem bothSidesRules (o : BothSides.RowOrder) {u p q v : Fin 4 → Coeff}
    (h : ARules (u ∘ o) (p ∘ o) (q ∘ o) (v ∘ o)) :
    BothSides.Rules o (fifth u) (fifth p) (fifth q) (fifth v) :=
  ⟨front4 o h.uFront, front4 o h.pFront, reverseFront4 o h.qFront, reverseFront4 o h.vFront⟩

private def reindex {ι κ : Type*} {r : ι → Row n} {z t : Fin 5}
    (o : κ → ι) (c : SharedForms S r z t) : SharedForms S (r ∘ o) z t where
  f := c.f
  gap := c.gap
  coeff := c.coeff ∘ o
  form i := c.form (o i)

/-- Four labeled rows with the two block coefficients sorted in the order o. -/
theorem bothSides_of_forms (o : BothSides.RowOrder) {r : Fin 4 → Row n}
    (hn : ∀ i, n i ∈ S) (geo : ∀ i, Geometry (r i))
    (ha : StrictAnti (fun i ↦ (r (o i)).a)) (hb : StrictMono (fun i ↦ (r (o i)).b))
    (u : SharedForms S r 2 3) (p : SharedForms S r 3 2)
    (q : SharedForms S (fun i ↦ swapRow (r i)) 2 3)
    (v : SharedForms S (fun i ↦ swapRow (r i)) 3 2) :
    BothSides.Rules o (fifth u.coeff) (fifth p.coeff) (fifth q.coeff) (fifth v.coeff) :=
  bothSidesRules o (u := u.coeff) (p := p.coeff) (q := q.coeff) (v := v.coeff)
    (aRules (rows := r ∘ o) hn (fun i => geo (o i)) ha hb
      (reindex o u) (reindex o p) (reindex o q) (reindex o v))

private theorem forwardPair {x y z w : ι → Coeff}
    (front : Front x y z) (back : Front (ι := ιᵒᵈ) z w x)
    {i j k l : ι} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    MixedFour.ForwardPair (fifth x i) (fifth x j) (fifth z k) (fifth z l) :=
  ⟨fun rise => (front.fwd hij hjk rise).2,
   fun drop => (back.fwd (i := l) (j := k) (k := j) hkl hjk drop).2⟩

/-- All order inputs used in the five-row obstruction, including the strict
side comparisons for q at the (4,5) and (2,4) positions. -/
theorem orderInputs {u p q v : Fin 5 → Coeff} (h : ARules u p q v) :
    MixedFour.OrderInputs (fifth u) (fifth p) (fifth q) (fifth v) (fun i => (q i).side) := by
  have v34 := h.vFront.opposite (i := (3 : Fin 5)) (j := (2 : Fin 5))
    (by decide) ⟨(0 : Fin 5), by decide⟩
  have v45 := h.vFront.opposite (i := (4 : Fin 5)) (j := (3 : Fin 5))
    (by decide) ⟨(0 : Fin 5), by decide⟩
  have q45 := h.qFront.opposite (i := (4 : Fin 5)) (j := (3 : Fin 5))
    (by decide) ⟨(0 : Fin 5), by decide⟩
  have q24 := h.qFront.opposite (i := (3 : Fin 5)) (j := (1 : Fin 5))
    (by decide) ⟨(0 : Fin 5), by decide⟩
  have p23 := h.pFront.opposite (i := 1) (j := 2) (by decide) ⟨4, by decide⟩
  exact {
    uv1234 := forwardPair h.uFront h.vFront (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide)
    uv1245 := forwardPair h.uFront h.vFront (i := 0) (j := 1) (k := 3) (l := 4)
      (by decide) (by decide) (by decide)
    pq1245 := forwardPair h.pFront h.qFront (i := 0) (j := 1) (k := 3) (l := 4)
      (by decide) (by decide) (by decide)
    pq2345 := forwardPair h.pFront h.qFront (i := 1) (j := 2) (k := 3) (l := 4)
      (by decide) (by decide) (by decide)
    v34_ne := v34.fifth_ne.symm
    v45_ne := v45.fifth_ne.symm
    q45_ne := q45.fifth_ne.symm
    p23_ne := p23.fifth_ne
    revFwdQ455 := fun rise =>
      (h.qFront.bwd (r := (4 : Fin 5)) (i := (4 : Fin 5)) (j := (3 : Fin 5))
        le_rfl (by decide) ⟨(0 : Fin 5), by decide⟩ rise).1
    revFwdV455 := fun rise =>
      (h.vFront.bwd (r := (4 : Fin 5)) (i := (4 : Fin 5)) (j := (3 : Fin 5))
        le_rfl (by decide) ⟨(0 : Fin 5), by decide⟩ rise).1
    bwdP223 := fun drop =>
      (h.pFront.bwd (r := 1) (i := 1) (j := 2) le_rfl (by decide) ⟨4, by decide⟩ drop).2
    anti45 := q45.rise_iff.mp
    anti24 := q24.drop_iff.mpr
    revFwdQ245 := fun rise =>
      (h.qFront.bwd (r := (4 : Fin 5)) (i := (3 : Fin 5)) (j := (1 : Fin 5))
        (by decide) (by decide) ⟨(0 : Fin 5), by decide⟩ rise).1
    revFwdV344 := fun rise =>
      (h.vFront.bwd (r := (3 : Fin 5)) (i := (3 : Fin 5)) (j := (2 : Fin 5))
        le_rfl (by decide) ⟨(0 : Fin 5), by decide⟩ rise).1 }

end Bresinsky.CrossRules
