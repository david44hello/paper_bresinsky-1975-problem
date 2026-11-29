/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CubeBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The gap in Theorem 1.1(2) -/

@[expose] public section

namespace Bresinsky

def cubeF (m : ℕ) : ℕ := 4*m^4 + 12*m^3 + 11*m^2 + m - 1

/-- The Frobenius gap of the pair of consecutive weights. -/
private theorem pair_gap (m p q : ℤ) (hm : 2 ≤ m) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*m + q*(m+1) ≠ m^2-m-1 := by
  intro he
  by_cases hs : m-1 ≤ p+q
  · nlinarith only [he, hq, mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ m by omega)]
  · have hle : p+q ≤ m-2 := by omega
    nlinarith only [he, hp, hle,
      mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ m by omega)]

private theorem gap_box (m L r p q : ℤ) (hm : 2 ≤ m)
    (hr : 0 ≤ r) (hrL : r ≤ L) (hp : 0 ≤ p) (hpL : p ≤ L)
    (hq : 0 ≤ q) (hqL : q ≤ L) :
    L*(m*(m+1)*(2*m+3)) + r*(2*(m+1)^2) + p*m + q*(m+1) ≠
      4*m^4 + 12*m^3 + 11*m^2 + m - 1 := by
  intro he
  let A := (m+1)*(2*m+3)
  let u := p*m + q*(m+1)
  let k := 2*m^2 + m - (m*L+r)
  have hk : m*L+r = 2*m^2+m-k := by dsimp [k]; ring
  have hu : u = k*A-(2*m+1) + r*(m+1) := by
    dsimp [k,A,u]; nlinarith only [he]
  have hm0 : 0 ≤ m := by omega
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg m]
  have hu0 : 0 ≤ u := add_nonneg (mul_nonneg hp hm0) (mul_nonneg hq (by omega))
  have hucap : u ≤ L*(2*m+1) := by
    dsimp [u]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpL) hm0,
      mul_nonneg (sub_nonneg.mpr hqL) (show 0 ≤ m+1 by omega)]
  have hk0 : 0 ≤ k := by
    by_contra! hn
    have hh := mul_nonneg (show 0 ≤ -1-k by omega) (show 0 ≤ A-1 by omega)
    dsimp [A] at hh hu
    nlinarith only [hh, hu, hu0, hk, hm,
      mul_nonneg (sub_nonneg.mpr hrL) hm0]
  have hk1 : k ≤ 1 := by
    by_contra! hn
    have hl : L ≤ 2*m := by
      by_contra! h
      have := mul_nonneg (show 0 ≤ L-(2*m+1) by omega) hm0
      nlinarith only [this, hk, hr, hn]
    have hh := mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ A by omega)
    dsimp [A] at hh hu
    nlinarith only [hh, hu, hucap, hm, mul_nonneg hr (show 0 ≤ m+1 by omega),
      mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2*m+1 by omega)]
  rcases (show k = 0 ∨ k = 1 by omega) with heq | heq
  · rw [heq] at hk hu
    have hl : 2*m ≤ L := by
      by_contra! h
      nlinarith only [hk, hrL, hm, mul_nonneg (show 0 ≤ 2*m-1-L by omega) hm0, h]
    have hh : L ≤ 2*m+1 := by
      by_contra! h
      nlinarith only [hk, hr, hm, mul_nonneg (show 0 ≤ L-(2*m+2) by omega) hm0]
    rcases (show L = 2*m ∨ L = 2*m+1 by omega) with heq | heq
    · rw [heq] at hk
      have hh : r = m := by nlinarith only [hk]
      rw [hh] at hu
      exact pair_gap m p q hm hp hq (by dsimp [u] at hu; nlinarith only [hu])
    · rw [heq] at hk
      have hh : r = 0 := by nlinarith only [hk]
      rw [hh] at hu
      nlinarith only [hu, hu0, hm]
  · rw [heq] at hk hu
    have hl : 2*m-1 ≤ L := by
      by_contra! h
      nlinarith only [hk, hrL, hm, mul_nonneg (show 0 ≤ 2*m-2-L by omega) hm0, h]
    have hh : L ≤ 2*m := by
      by_contra! h
      nlinarith only [hk, hr, mul_nonneg (show 0 ≤ L-(2*m+1) by omega) hm0]
    rcases (show L = 2*m-1 ∨ L = 2*m by omega) with heq | heq
    · rw [heq] at hk hucap
      have hh : r = 2*m-1 := by nlinarith only [hk]
      rw [hh] at hu
      dsimp [A] at hu
      nlinarith only [hu, hucap, hm]
    · rw [heq] at hk
      have hh : r = m-1 := by nlinarith only [hk]
      rw [hh] at hu
      dsimp [A,u] at hu
      apply pair_gap m (L-p) (L-q) hm (by omega) (by omega)
      rw [heq]
      nlinarith only [hu]

theorem cubeF_not_mem {m : ℕ} (hm : 2 ≤ m) : cubeF m ∉ H8 m := by
  intro hx
  obtain ⟨L, r, p, q, hr, hp, hq, he⟩ := mem_iff_box.mp hx
  apply gap_box m L r p q (by exact_mod_cast hm)
    (by positivity) (by exact_mod_cast hr) (by positivity) (by exact_mod_cast hp)
    (by positivity) (by exact_mod_cast hq)
  unfold boxValue base layer cubeF at he
  have hpos : 1 ≤ 4*m^4 + 12*m^3 + 11*m^2 + m := by omega
  zify [hpos] at he
  linarith only [he]

end Bresinsky
