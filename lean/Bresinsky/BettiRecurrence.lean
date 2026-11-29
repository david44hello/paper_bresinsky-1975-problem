/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Choose.Basic

/-! # The numerical implication in Theorem 1.2(2)

The homological index is an integer, so a shift at degree zero uses degree
`-1`. The recurrence is an input. Applying these results to the glued
semigroup rings still requires proving the recurrence for their Betti numbers
and identifying the Betti numbers of the initial ring.
-/

@[expose] public section

namespace Bresinsky.BettiRecurrence

open Finset

private theorem sum_choose_succ (r : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (r + 1 + 1), (r + 1).choose j * f j) =
      (∑ j ∈ range (r + 1), r.choose j * f j) +
        ∑ j ∈ range (r + 1), r.choose j * f (j + 1) := by
  let t (j : ℕ) := r.choose j * f j
  -- The extra last coefficient in row r is zero, so we may shift the range.
  have shift : (∑ j ∈ range (r + 1), t (j + 1)) + t 0 =
      ∑ j ∈ range (r + 1), t j := by
    rw [← sum_range_succ' t (r + 1), sum_range_succ t (r + 1)]
    simp only [t, show r.choose (r + 1) = 0 from Nat.choose_succ_self r,
      Nat.zero_mul, Nat.add_zero]
  calc
    _ = ((∑ j ∈ range (r + 1), r.choose j * f (j + 1)) +
          ∑ j ∈ range (r + 1), t (j + 1)) + t 0 := by
      rw [sum_range_succ' (fun j ↦ (r + 1).choose j * f j) (r + 1)]
      simp only [t, Nat.choose_succ_succ', Nat.choose_zero_right, Nat.add_mul, sum_add_distrib]
    _ = _ := by rw [Nat.add_assoc, shift, Nat.add_comm]

variable {b : ℕ → ℤ → ℕ}
  (step : ∀ (r : ℕ) (i : ℤ), b (r + 1) i = b r i + b r (i - 1))

include step in
/-- After `r` gluings, each entry is the binomial convolution of row zero. -/
theorem convolution (r : ℕ) (i : ℤ) :
    b r i = ∑ j ∈ range (r + 1), r.choose j * b 0 (i - (j : ℤ)) := by
  induction r generalizing i with
  | zero => simp [sum_range_one]
  | succ r ih =>
    have shift (j : ℕ) : i - ((j + 1 : ℕ) : ℤ) = i - 1 - (j : ℤ) := by omega
    rw [step r i, ih i, ih (i - 1)]
    simpa only [shift] using (sum_choose_succ r (fun j ↦ b 0 (i - (j : ℤ)))).symm

/-- Support, endpoint values, and the uniform interior bound at stage `r`. -/
structure RowBounds (m r : ℕ) (a : ℤ → ℕ) : Prop where
  outside : ∀ i : ℤ, i < 0 ∨ (r : ℤ) + 7 < i → a i = 0
  left : a 0 = 1
  right : a ((r : ℤ) + 7) = 1
  interior : ∀ i : ℤ, 1 ≤ i → i ≤ (r : ℤ) + 6 → m - 3 ≤ a i

include step in
/-- The base estimates propagate to every row of any table satisfying `step`. -/
theorem rowBounds {m : ℕ} (base : RowBounds m 0 (b 0)) (r : ℕ) :
    RowBounds m r (b r) := by
  induction r with
  | zero => exact base
  | succ r ih =>
    constructor
    · intro i hi
      rw [step r i, ih.outside i (by omega), ih.outside (i - 1) (by omega)]
    · rw [step r 0, ih.left, ih.outside (0 - 1) (Or.inl (by decide)), Nat.add_zero]
    · have beyond := ih.outside ((r.succ : ℤ) + 7) (Or.inr (by omega))
      have pred : (r.succ : ℤ) + 7 - 1 = (r : ℤ) + 7 := by omega
      rw [step r _, beyond, pred, ih.right, Nat.zero_add]
    · intro i hlo hhi
      rw [step r i]
      by_cases h : i ≤ (r : ℤ) + 6
      · exact Nat.le_add_right_of_le (ih.interior i hlo h)
      · exact Nat.le_add_left_of_le (ih.interior (i - 1) (by omega) (by omega))

end Bresinsky.BettiRecurrence
