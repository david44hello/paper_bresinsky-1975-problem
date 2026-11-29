/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PseudoFrobenius
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Alternating count of the semigroup Koszul basis below a weight bound

For a fixed ordered wedge on I, the residual exponent can be any semigroup
element at most N minus the weight of I. Above the conductor this count is
affine in the weight of I. Two distinct vertices suffice for cancellation.
-/

public noncomputable section

namespace Bresinsky.KoszulEulerCount

private def alternating {ι : Type*} (s : Finset ι) (f : Finset ι → ℤ) :=
  ∑ I ∈ s.powerset, (-1 : ℤ)^I.card * f I

private theorem alternating_congr {ι : Type*} (s : Finset ι) {f g : Finset ι → ℤ}
    (he : ∀ I ⊆ s, f I = g I) : alternating s f = alternating s g :=
  Finset.sum_congr rfl fun I hI => congrArg _ (he I (Finset.mem_powerset.mp hI))

private theorem alternating_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (f : Finset ι → ℤ) :
    alternating (insert a s) f = alternating s (fun I => f I - f (insert a I)) := by
  unfold alternating
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  have hnot : a ∉ I := fun hi => ha (Finset.mem_powerset.mp hI hi)
  rw [Finset.card_insert_of_notMem hnot, pow_succ]
  ring

private theorem alternating_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (b : ℤ) :
    alternating s (fun _ => b) = 0 := by
  classical
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.insert_erase ha, alternating_insert (Finset.notMem_erase a s)]
  simp [alternating]

theorem alternating_affine {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card)
    (g : ι → ℤ) (b : ℤ) :
    (∑ I ∈ s.powerset, (-1 : ℤ)^I.card * (b - ∑ i ∈ I, g i)) = 0 := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hrem : (s.erase a).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha]
    omega)
  change alternating s (fun I => b - ∑ i ∈ I, g i) = 0
  rw [← Finset.insert_erase ha, alternating_insert (Finset.notMem_erase a s)]
  refine (alternating_congr _ (g := fun _ => g a) ?_).trans (alternating_const _ hrem _)
  intro I hI
  have hn : a ∉ I := fun hi => Finset.notMem_erase a s (hI hi)
  rw [Finset.sum_insert hn]
  ring

/-- Number of available semigroup exponents through the inclusive cutoff. -/
def count (S : AddSubmonoid ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.range (n+1)).filter (fun x => x ∈ S)).card

open scoped Classical in
/-- Translating a residual exponent by a fixed wedge weight counts the
degrees through N in which that wedge occurs, including both endpoints. -/
theorem count_translates (S : AddSubmonoid ℕ) (N w : ℕ) (hw : w ≤ N) :
    ((Finset.range (N+1)).filter (fun h => w ≤ h ∧ h-w ∈ S)).card = count S (N-w) := by
  classical
  let A := (Finset.range (N-w+1)).filter (fun x => x ∈ S)
  have eqSets : (Finset.range (N+1)).filter (fun h => w ≤ h ∧ h-w ∈ S) =
      A.image (fun x => x+w) := by
    ext h
    simp only [A, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hN, hlow, hx⟩
      exact ⟨h-w, ⟨by omega, hx⟩, Nat.sub_add_cancel hlow⟩
    · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
      exact ⟨by omega, by omega, by simpa only [Nat.add_sub_cancel] using hs⟩
  rw [eqSets]
  exact Finset.card_image_of_injective A (fun _ _ he => Nat.add_right_cancel he)

private theorem count_plus_gaps (S : AddSubmonoid ℕ) {c : ℕ} (hc : ∀ x, c ≤ x → x ∈ S) :
    ∃ b : ℕ, ∀ k, c ≤ k → count S k + b = k+1 := by
  classical
  let gaps := (Finset.range c).filter (fun x => x ∉ S)
  refine ⟨gaps.card, ?_⟩
  intro k hk
  have he : (Finset.range (k+1)).filter (fun x => x ∉ S) = gaps := by
    ext x
    simp only [gaps, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hx⟩
      exact ⟨lt_of_not_ge (fun hlarge => hx (hc x hlarge)), hx⟩
    · rintro ⟨hlt, hx⟩
      exact ⟨by omega, hx⟩
  simpa only [count, he, Finset.card_range] using
    (Finset.range (k+1)).card_filter_add_card_filter_not (fun x => x ∈ S)

/-- Signed dimension of the truncated Koszul chain groups, before passing
to homology. Each subset contributes once with its homological sign. -/
theorem alternating_count (S : AddSubmonoid ℕ) {e c N : ℕ} (he : 2 ≤ e) (g : Fin e → ℕ)
    (hc : ∀ x, c ≤ x → x ∈ S) (hN : c + ∑ i, g i ≤ N) :
    (∑ I ∈ (Finset.univ : Finset (Fin e)).powerset,
      (-1 : ℤ)^I.card * (count S (N - ∑ i ∈ I, g i) : ℤ)) = 0 := by
  classical
  obtain ⟨b, hb⟩ := count_plus_gaps S hc
  refine (alternating_congr Finset.univ
    (g := fun I => (N : ℤ) + 1 - b - ∑ i ∈ I, (g i : ℤ)) ?_).trans
    (alternating_affine Finset.univ (by simpa using he) _ _)
  intro I hI
  have hsum : ∑ i ∈ I, g i ≤ ∑ i, g i := Finset.sum_le_sum_of_subset hI
  have countEq := hb (N - ∑ i ∈ I, g i) (by omega)
  have castSum : ((∑ i ∈ I, g i : ℕ) : ℤ) = ∑ i ∈ I, (g i : ℤ) := Nat.cast_sum I g
  omega

end Bresinsky.KoszulEulerCount
