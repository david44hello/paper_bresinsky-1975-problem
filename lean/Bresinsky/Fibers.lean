/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-point cone fibers in Section 4

The cone coordinates are the length, the high-layer count, and the two
Boolean-coordinate counts.  The upper bounds on the three counts are part
of the left side of each fiber equivalence.
-/

@[expose] public section

namespace Bresinsky.Fibers

/-- The smallest generator of the eight-generator family. -/
abbrev a (m : ℕ) : ℕ := base m

/-- The difference between the high and low layers. -/
abbrev D (m : ℕ) : ℕ := layer m

/-- The degree map Ψ on cone coordinates. -/
def eval (m L high c₁ c₂ : ℕ) : ℕ :=
  L * a m + high * D m + c₁ * m + c₂ * (m + 1)

/-- The degree used for the second Betti number. -/
def y1 (m k : ℕ) : ℕ := (m + 2) * a m + k * D m + m * (m + 1)

/-- The degree used for the third Betti number. -/
def y2 (m k : ℕ) : ℕ := (m + 3) * a m + k * D m + m * (m + 2)

private def largest (m : ℕ) : ℕ := a m + D m + m + (m + 1)

/-- A length at most n undershoots the degree even with all counts maximal.
A length at least n + 2 overshoots it even with all counts zero. -/
private theorem recover_length {m L high c₁ c₂ y n : ℕ}
    (hh : high ≤ L) (h₁ : c₁ ≤ L) (h₂ : c₂ ≤ L)
    (he : eval m L high c₁ c₂ = y)
    (hlo : n * largest m < y) (hhi : y < (n + 2) * a m) :
    L = n + 1 := by
  have lower : L * a m ≤ y := by
    rw [← he, eval]
    omega
  have upper : y ≤ L * largest m := by
    calc
      y = eval m L high c₁ c₂ := he.symm
      _ ≤ L * a m + L * D m + L * m + L * (m + 1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul_right _ hh)) (Nat.mul_le_mul_right _ h₁))
          (Nat.mul_le_mul_right _ h₂)
      _ = L * largest m := by unfold largest; ring
  by_cases hs : L ≤ n
  · exact (Nat.not_lt_of_ge (upper.trans (Nat.mul_le_mul_right _ hs)) hlo).elim
  by_cases hb : n + 2 ≤ L
  · exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right _ hb).trans lower) hhi).elim
  omega

/-- At fixed length, changing the high-layer count by one forces the
remaining weight outside its attainable interval. -/
private theorem recover_high {m L high c₁ c₂ k u : ℕ}
    (h₁ : c₁ ≤ L) (h₂ : c₂ ≤ L)
    (he : high * D m + (c₁ * m + c₂ * (m + 1)) = k * D m + u)
    (hu : u < D m) (hcap : L * (2 * m + 1) < D m + u) :
    high = k ∧ c₁ * m + c₂ * (m + 1) = u := by
  have bound : c₁ * m + c₂ * (m + 1) ≤ L * (2 * m + 1) := by
    calc
      _ ≤ L * m + L * (m + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₂)
      _ = _ := by ring
  have hh : high = k := by
    rcases lt_trichotomy high k with hlt | heq | hgt
    · have step := Nat.mul_le_mul_right (D m) (show high + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at step
      omega
    · exact heq
    · have step := Nat.mul_le_mul_right (D m) (show k + 1 ≤ high by omega)
      rw [Nat.add_mul, Nat.one_mul] at step
      omega
  rw [hh] at he
  exact ⟨hh, Nat.add_left_cancel he⟩

/-- Reduction modulo m forces c₂ to be a multiple of m. Below 2m only
the multiples 0 and m occur, and each determines c₁ by cancellation. -/
private theorem recover_counts {m r c₁ c₂ : ℕ} (hm : 0 < m) (hb : c₂ < 2 * m)
    (hw : c₁ * m + c₂ * (m + 1) = m * (m + 1 + r)) :
    (c₁ = r ∧ c₂ = m) ∨ (c₁ = m + 1 + r ∧ c₂ = 0) := by
  have hd : m ∣ (c₁ + c₂) * m + c₂ :=
    ⟨m + 1 + r, calc
      (c₁ + c₂) * m + c₂ = c₁ * m + c₂ * (m + 1) := by ring
      _ = m * (m + 1 + r) := hw⟩
  obtain ⟨q, hq⟩ := (Nat.dvd_add_iff_right (Nat.dvd_mul_left m (c₁ + c₂))).mpr hd
  have small : q ≤ 1 := by
    by_contra h
    have step := Nat.mul_le_mul_left m (show 2 ≤ q by omega)
    rw [Nat.mul_comm m 2, ← hq] at step
    omega
  have cases_q : q = 0 ∨ q = 1 := by omega
  rcases cases_q with hzero | hone
  · rw [hzero, Nat.mul_zero] at hq
    rw [hq] at hw
    right
    exact ⟨Nat.eq_of_mul_eq_mul_right hm (by nlinarith only [hw]), hq⟩
  · rw [hone, Nat.mul_one] at hq
    rw [hq] at hw
    left
    exact ⟨Nat.eq_of_mul_eq_mul_right hm (by nlinarith only [hw]), hq⟩

/-- The two cone points p₀ and p₁ above y₁(k) in the proof of Lemma b2. -/
theorem y1_fiber_iff (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m)
    (L' high c₁ c₂ : ℕ) :
    (high ≤ L' ∧ c₁ ≤ L' ∧ c₂ ≤ L' ∧ eval m L' high c₁ c₂ = y1 m k) ↔
    L' = m + 2 ∧ high = k ∧
      ((c₁ = 0 ∧ c₂ = m) ∨ (c₁ = m + 1 ∧ c₂ = 0)) := by
  constructor
  · rintro ⟨hh, h₁, h₂, he⟩
    have hL : L' = m + 2 := by
      apply recover_length (n := m + 1) hh h₁ h₂ he
      · have lo := Nat.mul_le_mul_right (D m) hk
        dsimp only [largest, y1, a, base, D, layer] at lo ⊢
        nlinarith only [lo, hm, Nat.zero_le (m * m)]
      · have hi := Nat.mul_le_mul_right (D m) (show k + 1 ≤ m by omega)
        dsimp only [y1, a, base, D, layer] at hi ⊢
        nlinarith only [hi, hm, Nat.zero_le (m * m)]
    subst L'
    have hsum : high * D m + (c₁ * m + c₂ * (m + 1)) = k * D m + m * (m + 1) := by
      unfold eval y1 at he
      omega
    obtain ⟨hlayer, hw⟩ := recover_high h₁ h₂ hsum
      (by dsimp only [D, layer]; nlinarith only [hm, Nat.zero_le (m * m)])
      (by dsimp only [D, layer]; nlinarith only [hm, Nat.mul_le_mul_left m hm])
    exact ⟨rfl, hlayer, recover_counts (r := 0) (by omega) (by omega) hw⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      refine ⟨by omega, by omega, by omega, ?_⟩ <;> unfold eval y1 <;> ring

/-- The two cone points q₀ and q₁ above y₂(k) in the proof of Lemma b3. -/
theorem y2_fiber_iff (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m)
    (L' high c₁ c₂ : ℕ) :
    (high ≤ L' ∧ c₁ ≤ L' ∧ c₂ ≤ L' ∧ eval m L' high c₁ c₂ = y2 m k) ↔
    L' = m + 3 ∧ high = k ∧
      ((c₁ = 1 ∧ c₂ = m) ∨ (c₁ = m + 2 ∧ c₂ = 0)) := by
  constructor
  · rintro ⟨hh, h₁, h₂, he⟩
    have hL : L' = m + 3 := by
      apply recover_length (n := m + 2) hh h₁ h₂ he
      · have lo := Nat.mul_le_mul_right (D m) hk
        dsimp only [largest, y2, a, base, D, layer] at lo ⊢
        nlinarith only [lo, hm, Nat.zero_le (m * m)]
      · have hi := Nat.mul_le_mul_right (D m) (show k + 1 ≤ m by omega)
        dsimp only [y2, a, base, D, layer] at hi ⊢
        nlinarith only [hi, hm, Nat.zero_le (m * m)]
    subst L'
    have hsum : high * D m + (c₁ * m + c₂ * (m + 1)) = k * D m + m * (m + 2) := by
      unfold eval y2 at he
      omega
    obtain ⟨hlayer, hw⟩ := recover_high h₁ h₂ hsum
      (by dsimp only [D, layer]; nlinarith only [hm, Nat.zero_le (m * m)])
      (by dsimp only [D, layer]; nlinarith only [hm, Nat.mul_le_mul_left m hm])
    exact ⟨rfl, hlayer, recover_counts (r := 1) (by omega) (by omega) hw⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      refine ⟨by omega, by omega, by omega, ?_⟩ <;> unfold eval y2 <;> ring

end Bresinsky.Fibers
