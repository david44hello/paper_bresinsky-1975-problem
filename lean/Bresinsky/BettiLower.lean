/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.DivisorHomology
public import Bresinsky.TorRanks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Lower bounds on the second and third Betti numbers of the cube semigroup ring

The local hypothesis `hBrunsHerzog` in each theorem specializes W. Bruns and
J. Herzog, *Semigroup rings and simplicial complexes*, Journal of Pure and
Applied Algebra 122 (1997), 185–208, §1, pp. 186–187, Proposition 1.1(2)
and the graded decomposition immediately preceding it. We take the monomial
ideal in the semigroup ring to be zero, so the relative subcomplex is void.
For `2 ≤ m`, `cube_atoms`, `gen_strictMono`, and `gen_window` identify the
eight displayed generators as the distinct minimal positive generators.

The hypothesis fixes every value of the finite multiplicity function and its
sum, the latter being the dimension of the actual ungraded Tor space.
Identifying a specific graded Tor component requires more than these numerical
equalities. The witness degrees and their contributions are proved below.
-/

public section

namespace Bresinsky.BettiLower

universe u

private theorem degree_strictMono (m a b : ℕ) :
    StrictMono (fun k : ℕ => a + k * layer m + b) := by
  have hp : 0 < layer m :=
    Nat.mul_pos (by decide : 0 < 2) (pow_pos (Nat.succ_pos m) 2)
  intro k l hkl
  exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hkl hp) a) b

/-- Each distinct degree in the interval image contributes one to the support sum. -/
private theorem count_degrees {lo m : ℕ} (y : ℕ → ℕ) (hy : StrictMono y) (β : ℕ →₀ ℕ)
    (hone : ∀ k, lo ≤ k → k < m → β (y k) = 1) :
    m - lo ≤ β.sum (fun _ multiplicity => multiplicity) := by
  let s := (Finset.Ico lo m).image y
  have weight (h : ℕ) (hh : h ∈ s) : β h = 1 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh
    exact hone k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have hsub : s ⊆ β.support := by
    intro h hh
    apply Finsupp.mem_support_iff.mpr
    simp [weight h hh]
  calc
    m - lo = s.card := by
      dsimp only [s]
      rw [Finset.card_image_of_injective _ hy.injective, Nat.card_Ico]
    _ = ∑ _h ∈ s, (1 : ℕ) := Finset.card_eq_sum_ones s
    _ = ∑ h ∈ s, β h := Finset.sum_congr rfl fun h hh => (weight h hh).symm
    _ ≤ ∑ h ∈ β.support, β h := Finset.sum_le_sum_of_subset hsub
    _ = _ := rfl

/-- The degrees `y1 m k` for `2 ≤ k < m` contribute to the second Betti number. -/
theorem b2_lower (K : Type u) [Field K] (m : ℕ) (_hm : 2 ≤ m)
    (hBrunsHerzog :
      ∃ β : ℕ →₀ ℕ,
        (∀ h ∈ H8 m, β h = Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h 1)) ∧
        (∀ h ∉ H8 m, β h = 0) ∧
        TorRanks.bettiNumber K (gen m) 2 = β.sum (fun _ multiplicity => multiplicity)) :
    m - 2 ≤ TorRanks.bettiNumber K (gen m) 2 := by
  obtain ⟨β, hin, _, htotal⟩ := hBrunsHerzog
  rw [htotal]
  apply count_degrees (Fibers.y1 m) (degree_strictMono m ((m + 2) * base m) (m * (m + 1))) β
  intro k hk hkm
  have hmem : Fibers.y1 m k ∈ H8 m := by
    simpa only [Fibers.y1, Fibers.a, Fibers.D, boxValue, zero_mul, add_zero] using
      box_mem m (m + 2) k 0 m (by omega) (by omega) (by omega)
  exact (hin _ hmem).trans (DivisorHomology.y1_finrank K m k (by omega) hk hkm)

/-- The degrees `y2 m k` for `3 ≤ k < m` contribute to the third Betti number. -/
theorem b3_lower (K : Type u) [Field K] (m : ℕ) (_hm : 2 ≤ m)
    (hBrunsHerzog :
      ∃ β : ℕ →₀ ℕ,
        (∀ h ∈ H8 m, β h = Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h 2)) ∧
        (∀ h ∉ H8 m, β h = 0) ∧
        TorRanks.bettiNumber K (gen m) 3 = β.sum (fun _ multiplicity => multiplicity)) :
    m - 3 ≤ TorRanks.bettiNumber K (gen m) 3 := by
  obtain ⟨β, hin, _, htotal⟩ := hBrunsHerzog
  rw [htotal]
  apply count_degrees (Fibers.y2 m) (degree_strictMono m ((m + 3) * base m) (m * (m + 2))) β
  intro k hk hkm
  have hdeg : Fibers.y2 m k = boxValue m (m + 3) k 1 m := by
    simp only [Fibers.y2, Fibers.a, Fibers.D, boxValue]
    ring
  have hmem : Fibers.y2 m k ∈ H8 m := by
    rw [hdeg]
    exact box_mem m (m + 3) k 1 m (by omega) (by omega) (by omega)
  exact (hin _ hmem).trans (DivisorHomology.y2_finrank K m k (by omega) hk hkm)

end Bresinsky.BettiLower
