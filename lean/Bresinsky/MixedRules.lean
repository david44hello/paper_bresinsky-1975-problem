/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.StepBounds
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.OrderDual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Cross-comparisons of U and P in Theorem 1.3

The indices of the rows may belong to any linear order. Generator indices
are zero-based. The input from the preceding antitonicity lemma is the
strict reversal of the surviving right coefficient on pairs before the last
row. The two PF values may differ.
-/

@[expose] public section

namespace Bresinsky.MixedRules

open StepBounds (Row)

/-- The three surviving coefficients of a u or p complement. -/
structure Coeff where
  second : ℕ
  side : ℕ
  fifth : ℕ

variable {n : Fin 5 → ℕ} {S : AddSubmonoid ℕ}

/-- The signed A-form omits one copy of generator `z` and uses `w.side`
copies of generator `t`. The u form has `(z,t) = (2,3)`, the p form `(3,2)`. -/
def aForm (r : Row n) (z t : Fin 5) (w : Coeff) : ℤ :=
  ((r.a : ℤ) - 1) * n 0 + ((r.b : ℤ) + w.second) * n 1 -
    n z + (w.side : ℤ) * n t + (w.fifth : ℤ) * n 4

/-- All selected forms in one column represent a single gap. -/
structure SharedForms {ι : Type*} (S : AddSubmonoid ℕ) (rows : ι → Row n)
    (z t : Fin 5) where
  f : ℤ
  gap : ¬ IntMem S f
  coeff : ι → Coeff
  form : ∀ i, f = aForm (rows i) z t (coeff i)

/-- The unresolved input from strict antitonicity. A rise in the fifth
coefficient forces a strict drop in the side coefficient, and a drop forces
a strict rise. Only pairs with a row after `j` are tested. -/
def SideReversal {ι : Type*} [LT ι] (c : ι → Coeff) : Prop :=
  ∀ ⦃i j : ι⦄, i < j → (∃ k, j < k) →
    ((c i).fifth < (c j).fifth → (c j).side < (c i).side) ∧
    ((c j).fifth < (c i).fifth → (c i).side < (c j).side)

private theorem multiple_mem {g : ℕ} (hg : g ∈ S) {k : ℤ} (hk : 0 ≤ k) :
    IntMem S (k * (g : ℤ)) := by
  refine ⟨k.toNat * g, ?_, ?_⟩
  · simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem hg k.toNat
  · rw [Int.natCast_mul, show (k.toNat : ℤ) = k by omega]

/-- Add the form at `x` to the difference of the two forms for `fy`.
If the fifth coefficient covers the subtraction, all five multiples belong
to the semigroup. The middle two terms display the cancellation of the
negative generator in the form at `x`. -/
theorem threeTerm_mem (hn : ∀ v, n v ∈ S) {z t : Fin 5} {x s d : Row n}
    {wx ws wd : Coeff} {fx fy : ℤ}
    (hx : fx = aForm x t z wx) (hs : fy = aForm s z t ws) (hd : fy = aForm d z t wd)
    (h₀ : 0 ≤ (x.a : ℤ) + s.a - d.a - 1)
    (h₁ : 0 ≤ (x.b : ℤ) + wx.second + s.b + ws.second - d.b - wd.second)
    (hside : wd.side < ws.side) (hfifth : wd.fifth ≤ wx.fifth + ws.fifth) :
    IntMem S fx := by
  have cert : fx =
      ((x.a : ℤ) + s.a - d.a - 1) * n 0 +
      ((x.b : ℤ) + wx.second + s.b + ws.second - d.b - wd.second) * n 1 +
      ((ws.side : ℤ) - wd.side - 1) * n t + (wx.side : ℤ) * n z +
      ((wx.fifth : ℤ) + ws.fifth - wd.fifth) * n 4 := by
    unfold aForm at hx hs hd
    linear_combination hx + hs - hd
  rw [cert]
  refine intMem_add ?_ (multiple_mem (hn 4) (by omega))
  refine intMem_add ?_ (multiple_mem (hn z) (by omega))
  refine intMem_add ?_ (multiple_mem (hn t) (by omega))
  exact intMem_add (multiple_mem (hn 0) h₀) (multiple_mem (hn 1) h₁)

/-- Recover the full complement factorization from its three coefficients
and use the step bound for the corresponding missing generator. -/
private theorem step_of_form (hn : ∀ v, n v ∈ S) {z t : Fin 5}
    (cols : (z = 2 ∧ t = 3) ∨ (z = 3 ∧ t = 2)) {i j : Row n}
    (hij : j.a < i.a) {f : ℤ} (gap : ¬ IntMem S f) {w : Coeff}
    (form : f = aForm i z t w) : w.second < j.b - i.b := by
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let u : Fin 5 → ℕ := ![0, w.second, 0, w.side, w.fifth]
    apply StepBounds.step_u (hn := hn) (i := i) (j := j) (u := u) hij gap
    rw [form, i.left_eq]
    simp [aForm, StepBounds.weight, u, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring
  · let p : Fin 5 → ℕ := ![0, w.second, w.side, 0, w.fifth]
    apply StepBounds.step_p (hn := hn) (i := i) (j := j) (p := p) hij gap
    rw [form, i.left_eq]
    simp [aForm, StepBounds.weight, p, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring

section Ordered

variable {ι : Type*} [LinearOrder ι] {rows : ι → Row n}
  (hn : ∀ v, n v ∈ S) (ha : StrictAnti (fun i ↦ (rows i).a))
  (pos : ∀ i, 0 < (rows i).a)

include hn ha pos

/-- The stronger backward inequality retains the fifth term from the added form
from the three-term identity at rows `r + j - i`. -/
theorem backward_sum_lt {z t : Fin 5} (cols : (z = 2 ∧ t = 3) ∨ (z = 3 ∧ t = 2))
    (x : SharedForms S rows t z) (y : SharedForms S rows z t) (anti : SideReversal y.coeff)
    {r i j : ι} (hri : r ≤ i) (hij : i < j) (later : ∃ k, j < k)
    (drop : (y.coeff j).fifth < (y.coeff i).fifth) :
    (x.coeff r).fifth + (y.coeff j).fifth < (y.coeff i).fifth := by
  have hstep := step_of_form hn cols (i := rows i) (j := rows j) (ha hij) y.gap (y.form i)
  have hri' : (rows i).a ≤ (rows r).a := ha.antitone hri
  have hj := pos j
  by_contra h
  exact x.gap (threeTerm_mem hn (x.form r) (y.form j) (y.form i)
    (by omega) (by omega) ((anti hij later).2 drop) (by omega))

/-- The forward inequality uses the step from `j` to `k` for the identity
at rows `k + i - j`. -/
theorem forward_sum_lt {z t : Fin 5} (cols : (z = 2 ∧ t = 3) ∨ (z = 3 ∧ t = 2))
    (x : SharedForms S rows t z) (y : SharedForms S rows z t) (anti : SideReversal y.coeff)
    {i j k : ι} (hij : i < j) (hjk : j < k)
    (rise : (y.coeff i).fifth < (y.coeff j).fifth) :
    (x.coeff k).fifth + (y.coeff i).fifth < (y.coeff j).fifth := by
  have hstep := step_of_form hn cols (i := rows j) (j := rows k) (ha hjk) y.gap (y.form j)
  have hij' : (rows j).a < (rows i).a := ha hij
  have hk := pos k
  by_contra h
  exact x.gap (threeTerm_mem hn (x.form k) (y.form i) (y.form j)
    (by omega) (by omega) ((anti hij ⟨k, hjk⟩).1 rise) (by omega))

variable (u : SharedForms S rows 2 3) (p : SharedForms S rows 3 2)
  (antiU : SideReversal u.coeff) (antiP : SideReversal p.coeff)

include antiU antiP

/-- A-Bwd in both directions, including the case `r = i`. -/
theorem aBwd {r i j : ι} (hri : r ≤ i) (hij : i < j) (later : ∃ k, j < k) :
    ((u.coeff j).fifth < (u.coeff i).fifth → (p.coeff r).fifth < (u.coeff i).fifth) ∧
    ((p.coeff j).fifth < (p.coeff i).fifth → (u.coeff r).fifth < (p.coeff i).fifth) := by
  constructor
  · intro drop
    exact lt_of_le_of_lt (Nat.le_add_right _ _)
      (backward_sum_lt hn ha pos (Or.inl ⟨rfl, rfl⟩) p u antiU hri hij later drop)
  · intro drop
    exact lt_of_le_of_lt (Nat.le_add_right _ _)
      (backward_sum_lt hn ha pos (Or.inr ⟨rfl, rfl⟩) u p antiP hri hij later drop)

/-- A-Fwd in both directions. The last index `k` may be the final row. -/
theorem aFwd {i j k : ι} (hij : i < j) (hjk : j < k) :
    ((u.coeff i).fifth < (u.coeff j).fifth → (p.coeff k).fifth < (u.coeff j).fifth) ∧
    ((p.coeff i).fifth < (p.coeff j).fifth → (u.coeff k).fifth < (p.coeff j).fifth) := by
  constructor
  · intro rise
    exact lt_of_le_of_lt (Nat.le_add_right _ _)
      (forward_sum_lt hn ha pos (Or.inl ⟨rfl, rfl⟩) p u antiU hij hjk rise)
  · intro rise
    exact lt_of_le_of_lt (Nat.le_add_right _ _)
      (forward_sum_lt hn ha pos (Or.inr ⟨rfl, rfl⟩) u p antiP hij hjk rise)

end Ordered

/-- Exchange the first two generators for the q and v forms. -/
def swapGenerators (n : Fin 5 → ℕ) (v : Fin 5) : ℕ :=
  if v = 0 then n 1 else if v = 1 then n 0 else n v

/-- The corresponding actual row, with the same degree and right factorization. -/
def swapRow (r : Row n) : Row (swapGenerators n) where
  h := r.h
  a := r.b
  b := r.a
  c := r.c
  d := r.d
  e := r.e
  left_eq := r.left_eq.trans (add_comm _ _)
  right_eq := r.right_eq
  c_pos := r.c_pos
  d_pos := r.d_pos

private theorem swap_mem (hn : ∀ v, n v ∈ S) (v : Fin 5) : swapGenerators n v ∈ S := by
  unfold swapGenerators
  split
  · exact hn 1
  · split <;> exact hn _

section Reverse

variable {ι : Type*} [LinearOrder ι] {rows : ι → Row n}
  (hn : ∀ v, n v ∈ S) (hb : StrictMono (fun i ↦ (rows i).b))
  (pos : ∀ i, 0 < (rows i).b)
  (q : SharedForms S (fun i ↦ swapRow (rows i)) 2 3)
  (v : SharedForms S (fun i ↦ swapRow (rows i)) 3 2)
  (antiQ : SideReversal (ι := ιᵒᵈ) q.coeff) (antiV : SideReversal (ι := ιᵒᵈ) v.coeff)

include hn hb pos antiQ antiV

/-- A-Rev-Fwd between Q and V. Reversal on the dual order asks for a
predecessor of `j` in the original order. -/
theorem aRevFwd {j k r : ι} (hjk : j < k) (hkr : k ≤ r) (earlier : ∃ i, i < j) :
    ((q.coeff j).fifth < (q.coeff k).fifth → (v.coeff r).fifth < (q.coeff k).fifth) ∧
    ((v.coeff j).fifth < (v.coeff k).fifth → (q.coeff r).fifth < (v.coeff k).fifth) := by
  exact aBwd (ι := ιᵒᵈ) (rows := fun i ↦ swapRow (rows i))
    (hn := swap_mem hn) (ha := fun _ _ h ↦ hb h) (pos := pos)
    (u := q) (p := v) (antiU := antiQ) (antiP := antiV)
    (r := r) (i := k) (j := j) hkr hjk earlier

/-- A-Rev-Bwd between Q and V. Here `r` itself witnesses the predecessor. -/
theorem aRevBwd {r j k : ι} (hrj : r < j) (hjk : j < k) :
    ((q.coeff k).fifth < (q.coeff j).fifth → (v.coeff r).fifth < (q.coeff j).fifth) ∧
    ((v.coeff k).fifth < (v.coeff j).fifth → (q.coeff r).fifth < (v.coeff j).fifth) := by
  exact aFwd (ι := ιᵒᵈ) (rows := fun i ↦ swapRow (rows i))
    (hn := swap_mem hn) (ha := fun _ _ h ↦ hb h) (pos := pos)
    (u := q) (p := v) (antiU := antiQ) (antiP := antiV)
    (i := k) (j := j) (k := r) hjk hrj

end Reverse

end Bresinsky.MixedRules
