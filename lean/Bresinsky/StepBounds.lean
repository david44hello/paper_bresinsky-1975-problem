/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PseudoFrobenius
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.LinearCombination

/-! # Ordering-free step bounds for the mixed union

In the focused paper, Lemma `lem:stepbounds` uses the PF gap and the chosen
complement factorization at one end of each step. Indices in `Fin 5` start at
zero, so the paper's second coefficient of `u` is `u 1`.
-/

@[expose] public section

namespace Bresinsky.StepBounds

/-- The two chosen factorizations of one mixed-union degree. The fifth
coefficient can be zero or positive independently in each row. -/
structure Row (n : Fin 5 → ℕ) where
  h : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  left_eq : (h : ℤ) = (a : ℤ) * n 0 + (b : ℤ) * n 1
  right_eq : (h : ℤ) = (c : ℤ) * n 2 + (d : ℤ) * n 3 + (e : ℤ) * n 4
  c_pos : 0 < c
  d_pos : 0 < d

/-- Integer evaluation of a full five-coordinate complement factorization. -/
def weight (n w : Fin 5 → ℕ) : ℤ := ∑ k, (w k : ℤ) * n k

variable {S : AddSubmonoid ℕ} {n : Fin 5 → ℕ}

private theorem intMem_mul {g : ℕ} (hg : g ∈ S) {k : ℤ} (hk : 0 ≤ k) :
    IntMem S (k * (g : ℤ)) := by
  refine ⟨k.toNat * g, ?_, ?_⟩
  · simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem hg k.toNat
  · rw [Nat.cast_mul, show (k.toNat : ℤ) = k by omega]

/-- Removing the entire selected coordinate leaves the sum of the other four. -/
private theorem weight_sub_term_mem (hn : ∀ k, n k ∈ S) (w : Fin 5 → ℕ) (y : Fin 5) :
    IntMem S (weight n w - (w y : ℤ) * n y) := by
  refine ⟨∑ k ∈ Finset.univ.erase y, w k * n k, ?_, ?_⟩
  · apply S.sum_mem
    intro k _
    simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem (hn k) (w k)
  · apply eq_sub_iff_add_eq.mpr
    simpa only [weight, Nat.cast_sum, Nat.cast_mul] using
      (Finset.sum_erase_add Finset.univ (fun k ↦ (w k : ℤ) * n k) (Finset.mem_univ y))

/-- Orient the rows so the coefficient of column `x` decreases. Transfer the
second row's right factorization into the complement identity for the first.
If the tested coordinate `w y` covers the step, the identity represents `f`
in the semigroup. -/
theorem oriented (hn : ∀ k, n k ∈ S) {x y z t : Fin 5}
    {hi hj ai bi aj bj c d e : ℕ} {f : ℤ} {w : Fin 5 → ℕ}
    (hdec : aj < ai) (hc : 0 < c)
    (leftI : (hi : ℤ) = (ai : ℤ) * n x + (bi : ℤ) * n y)
    (leftJ : (hj : ℤ) = (aj : ℤ) * n x + (bj : ℤ) * n y)
    (rightJ : (hj : ℤ) = (c : ℤ) * n z + (d : ℤ) * n t + (e : ℤ) * n 4)
    (gap : ¬ IntMem S f) (rep : f - hi + n x + n z = weight n w) :
    w y < bj - bi := by
  have cert : f =
      ((ai : ℤ) - aj - 1) * n x + ((bi : ℤ) + w y - bj) * n y +
      ((c : ℤ) - 1) * n z + (d : ℤ) * n t + (e : ℤ) * n 4 +
      (weight n w - (w y : ℤ) * n y) := by
    linear_combination rep + leftI - leftJ + rightJ
  by_contra h
  apply gap
  rw [cert]
  refine intMem_add ?_ (weight_sub_term_mem hn w y)
  refine intMem_add ?_ (intMem_mul (hn 4) (by omega))
  refine intMem_add ?_ (intMem_mul (hn t) (by omega))
  refine intMem_add ?_ (intMem_mul (hn z) (by omega))
  exact intMem_add (intMem_mul (hn x) (by omega)) (intMem_mul (hn y) (by omega))

private theorem Row.left_swap (r : Row n) :
    (r.h : ℤ) = (r.b : ℤ) * n 1 + (r.a : ℤ) * n 0 :=
  r.left_eq.trans (add_comm _ _)

private theorem Row.right_swap (r : Row n) :
    (r.h : ℤ) = (r.d : ℤ) * n 3 + (r.c : ℤ) * n 2 + (r.e : ℤ) * n 4 := by
  rw [r.right_eq, add_comm ((r.c : ℤ) * n 2) ((r.d : ℤ) * n 3)]

variable (hn : ∀ k, n k ∈ S) (i j : Row n)
include hn

/-- The u bound uses the complement for the first and third generators at i. -/
theorem step_u (ha : j.a < i.a) {fu : ℤ} (gap : ¬ IntMem S fu) {u : Fin 5 → ℕ}
    (rep : fu - i.h + n 0 + n 2 = weight n u) : u 1 < j.b - i.b :=
  oriented hn ha j.c_pos i.left_eq j.left_eq j.right_eq gap rep

/-- The p bound exchanges the third and fourth generators. -/
theorem step_p (ha : j.a < i.a) {fp : ℤ} (gap : ¬ IntMem S fp) {p : Fin 5 → ℕ}
    (rep : fp - i.h + n 0 + n 3 = weight n p) : p 1 < j.b - i.b :=
  oriented hn ha j.d_pos i.left_eq j.left_eq j.right_swap gap rep

/-- The q bound starts at j and exchanges the first and second generators. -/
theorem step_q (hb : i.b < j.b) {fq : ℤ} (gap : ¬ IntMem S fq) {q : Fin 5 → ℕ}
    (rep : fq - j.h + n 1 + n 2 = weight n q) : q 0 < i.a - j.a :=
  oriented hn hb i.c_pos j.left_swap i.left_swap i.right_eq gap rep

/-- The v bound makes both column exchanges and starts at j. -/
theorem step_v (hb : i.b < j.b) {fv : ℤ} (gap : ¬ IntMem S fv) {v : Fin 5 → ℕ}
    (rep : fv - j.h + n 1 + n 3 = weight n v) : v 0 < i.a - j.a :=
  oriented hn hb i.d_pos j.left_swap i.left_swap i.right_swap gap rep

end Bresinsky.StepBounds
