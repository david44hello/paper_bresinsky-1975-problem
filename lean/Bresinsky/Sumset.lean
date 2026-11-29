/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The five assertions of the sumset lemma

All parameters, offsets, digits, and reflections are integers. The four
nonnegative multiplicities in `sumset` count 0, m, m+1, and 2m+1 in that
order. The zero summands count towards the prescribed length.
-/

@[expose] public section

namespace Bresinsky.Sumset

def sumset (m L : ℤ) : Set ℤ :=
  {u | ∃ a b c d : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a + b + c + d = L ∧ u = b*m + c*(m+1) + d*(2*m+1)}

def gapTriangle (m : ℤ) : Set ℤ :=
  {u | ∃ a b : ℤ, 0 ≤ a ∧ a ≤ m-2 ∧ a+1 ≤ b ∧ b ≤ m-1 ∧ u = a*m+b}

/-- The reflected set c − T, with signed subtraction on both sides of c. -/
def reflect (c : ℤ) (T : Set ℤ) : Set ℤ := {u | c-u ∈ T}

theorem mem_reflect_iff {c u : ℤ} {T : Set ℤ} :
    u ∈ reflect c T ↔ ∃ v ∈ T, u = c-v := by
  constructor
  · intro h
    exact ⟨c-u, h, by omega⟩
  · rintro ⟨v, hv, rfl⟩
    change c-(c-v) ∈ T
    rwa [show c-(c-v) = v by omega]

theorem sumset_subset_succ (m L : ℤ) : sumset m L ⊆ sumset m (L+1) := by
  rintro u ⟨a, b, c, d, ha, hb, hc, hd, len, val⟩
  exact ⟨a+1, b, c, d, by omega, hb, hc, hd, by omega, val⟩

theorem reflect_mem {m L u : ℤ} (hu : u ∈ sumset m L) :
    L*(2*m+1)-u ∈ sumset m L := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, len, val⟩ := hu
  refine ⟨d, c, b, a, hd, hc, hb, ha, by omega, ?_⟩
  rw [val, ← len]
  ring

theorem reflect_mem_iff {m L u : ℤ} : L*(2*m+1)-u ∈ sumset m L ↔ u ∈ sumset m L := by
  constructor
  · intro h
    have hh := reflect_mem h
    rwa [show L*(2*m+1)-(L*(2*m+1)-u) = u by ring] at hh
  · exact reflect_mem

theorem sumset_eq_reflect (m L : ℤ) :
    sumset m L = reflect (L*(2*m+1)) (sumset m L) :=
  Set.ext fun u => (reflect_mem_iff (m := m) (L := L) (u := u)).symm

/-- Part 1. The digit s counts the copies of m+1 and 2m+1. -/
theorem mem_sumset_iff {m L u : ℤ} :
    u ∈ sumset m L ↔ ∃ q s : ℤ, u = q*m+s ∧ 0 ≤ q ∧ q ≤ 2*L ∧
      max 0 (q-L) ≤ s ∧ s ≤ min q L := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, len, val⟩
    refine ⟨b+c+2*d, c+d, ?_, by omega, by omega, max_le (by omega) (by omega),
      le_min (by omega) (by omega)⟩
    rw [val]
    ring
  · rintro ⟨q, s, val, hq, hqL, lo, hi⟩
    let d := max 0 (q-L)
    have hd : 0 ≤ d := le_max_left _ _
    have hlen : q-L ≤ d := le_max_right _ _
    have hds : d ≤ s := lo
    have sq := hi.trans (min_le_left q L)
    have sL := hi.trans (min_le_right q L)
    have hrest : d ≤ q-s := max_le (by omega) (by omega)
    refine ⟨L-q+d, q-s-d, s-d, d, by omega, by omega, by omega, hd, by omega, ?_⟩
    rw [val]
    ring

theorem gapTriangle_subset (m : ℤ) (hm : 2 ≤ m) :
    gapTriangle m ⊆ Set.Icc (1 : ℤ) (m^2-m-1) := by
  rintro v ⟨a, b, ha, ha', hab, hb, rfl⟩
  have hm0 : 0 ≤ m := by omega
  exact ⟨by nlinarith only [mul_nonneg ha hm0, ha, hab],
    by nlinarith only [mul_le_mul_of_nonneg_right ha' hm0, hb]⟩

private theorem sumset_bounds {m L u : ℤ} (hm : 0 ≤ m) (hu : u ∈ sumset m L) :
    u ∈ Set.Icc (0 : ℤ) (L*(2*m+1)) := by
  obtain ⟨q, s, rfl, hq, hqL, lo, hi⟩ := mem_sumset_iff.mp hu
  have hs : 0 ≤ s := (le_max_left 0 (q-L)).trans lo
  exact ⟨add_nonneg (mul_nonneg hq hm) hs,
    by nlinarith only [mul_le_mul_of_nonneg_right hqL hm, hi.trans (min_le_right q L)]⟩

/-- A nonnegative remainder cannot represent a larger quotient than a
remainder below m represents at the same integer. -/
private theorem quotient_le {m Q R a b : ℤ} (hm : 0 ≤ m) (hR : 0 ≤ R) (hb : b < m)
    (eq : Q*m+R = a*m+b) : Q ≤ a := by
  by_contra h
  have step := mul_le_mul_of_nonneg_right (show a+1 ≤ Q by omega) hm
  nlinarith only [step, eq, hR, hb]

private theorem digits_unique {m q s a b : ℤ} (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hsm : s < m) (hb : 0 ≤ b) (hbm : b < m)
    (eq : q*m+s = a*m+b) : q = a ∧ s = b := by
  have hqa := le_antisymm (quotient_le hm hs hbm eq) (quotient_le hm hb hsm eq.symm)
  subst a
  exact ⟨rfl, add_left_cancel eq⟩

/-- Part 2, including noncanonical remainders R that may exceed m. -/
theorem not_gap_of_repr {m x Q R : ℤ} (hm : 2 ≤ m) (hx : x = Q*m+R)
    (hR : 0 ≤ R) (hRQ : R ≤ Q) : x ∉ gapTriangle m := by
  rintro ⟨a, b, ha, ha', hab, hb, eq⟩
  have hm0 : 0 ≤ m := by omega
  have hQa := quotient_le hm0 hR (show b < m by omega) (hx.symm.trans eq)
  have step := mul_le_mul_of_nonneg_right hQa hm0
  linarith only [hx, eq, step, hQa, hab, hRQ]

theorem not_gap_of_mem_sumset {m L u : ℤ} (hm : 2 ≤ m) (hu : u ∈ sumset m L) :
    u ∉ gapTriangle m := by
  obtain ⟨q, s, val, _, _, lo, hi⟩ := mem_sumset_iff.mp hu
  exact not_gap_of_repr hm val ((le_max_left 0 (q-L)).trans lo) (hi.trans (min_le_left q L))

theorem sumset_inter_gaps {m L : ℤ} (hm : 2 ≤ m) :
    sumset m L ∩ gapTriangle m = ∅ ∧
    sumset m L ∩ reflect (L*(2*m+1)) (gapTriangle m) = ∅ := by
  constructor
  · refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    intro u h
    exact (not_gap_of_mem_sumset hm h.1 h.2).elim
  · refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    intro u h
    exact (not_gap_of_mem_sumset hm (reflect_mem h.1) h.2).elim

/-- Gap membership for any given Euclidean representation of a nonnegative u. -/
theorem mem_gap_iff_digits {m u q s : ℤ} (val : u = q*m+s)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hsm : s < m) : u ∈ gapTriangle m ↔ q < s := by
  constructor
  · rintro ⟨a, b, ha, ha', hab, hb, eq⟩
    obtain ⟨hqa, hsb⟩ := digits_unique (by omega : 0 ≤ m) hs hsm
      (show 0 ≤ b by omega) (show b < m by omega) (val.symm.trans eq)
    omega
  · intro h
    exact ⟨q, s, hq, by omega, by omega, by omega, val⟩

private theorem euclidean_repr (u m : ℤ) : u = (u/m)*m+u%m := by
  calc
    u = u%m + m*(u/m) := (Int.emod_add_mul_ediv u m).symm
    _ = _ := by ring

/-- For positive deficit D, the ceiling of D/(m+1) is the first shift
reaching D. The upper bound records that its overshoot is at most m. -/
private theorem shift_for_deficit {m D : ℤ} (hm : 2 ≤ m) (hD : 0 < D) :
    ∃ r : ℤ, 0 ≤ r ∧ D ≤ r*(m+1) ∧ r*(m+1) ≤ D+m := by
  have den : 0 < m+1 := by omega
  have lo := Int.emod_nonneg (D+m) den.ne'
  have hi := Int.emod_lt_of_pos (D+m) den
  have div := euclidean_repr (D+m) (m+1)
  refine ⟨(D+m)/(m+1), Int.ediv_nonneg (by omega) den.le, ?_, ?_⟩ <;> omega

/-- Construct the representation for the lower half of the interval in part 3.
Doubling the half-interval inequality avoids rounding at an odd endpoint. -/
private theorem lower_half {m L u : ℤ} (hm : 2 ≤ m) (hL : m ≤ L) (hu : 0 ≤ u)
    (half : 2*u ≤ L*(2*m+1)) (outside : u ∉ gapTriangle m) : u ∈ sumset m L := by
  let q := u/m
  let s := u%m
  have hm0 : 0 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have val : u = q*m+s := euclidean_repr u m
  have hq : 0 ≤ q := Int.ediv_nonneg hu hm0
  have hs : 0 ≤ s := Int.emod_nonneg u hmpos.ne'
  have hsm : s < m := Int.emod_lt_of_pos u hmpos
  have sq : s ≤ q := le_of_not_gt (fun h => outside ((mem_gap_iff_digits val hq hs hsm).mpr h))
  apply mem_sumset_iff.mpr
  by_cases fits : q-L ≤ s
  · exact ⟨q, s, val, hq, by omega, max_le hs fits, le_min sq (by omega)⟩

  -- Replace (q,s) by (q-r,s+r*m), leaving its value fixed.
  obtain ⟨r, hr, reach, stop⟩ :=
    shift_for_deficit (D := q-L-s) hm (by omega)
  have pos : 0 ≤ s+r*m := add_nonneg hs (mul_nonneg hr hm0)
  have lower : q-r-L ≤ s+r*m := by nlinarith only [reach]
  have upper : s+r*m ≤ q-r := by nlinarith only [stop, hL]
  have scaled : (m+1)*(s+r*m) ≤ u-m*L+m^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left stop hm0, val]
  have cap : s+r*m ≤ L := by
    by_contra! greater
    have exceed := mul_lt_mul_of_pos_left greater (show 0 < m+1 by omega)
    nlinarith only [exceed, scaled, half, mul_le_mul_of_nonneg_left hL hm0, hm, hL]
  exact ⟨q-r, s+r*m, val.trans (by ring), by omega, by omega,
    max_le pos lower, le_min upper cap⟩

/-- Part 3. At lengths at least m, the two reflected gap triangles are the
only omissions in the entire closed interval. -/
theorem sumset_eq_interval_diff {m L : ℤ} (hm : 2 ≤ m) (hL : m ≤ L) :
    sumset m L = Set.Icc (0 : ℤ) (L*(2*m+1)) \
      (gapTriangle m ∪ reflect (L*(2*m+1)) (gapTriangle m)) := by
  ext u
  constructor
  · intro hu
    refine ⟨sumset_bounds (by omega) hu, ?_⟩
    rintro (hg | hg)
    · exact not_gap_of_mem_sumset hm hu hg
    · exact not_gap_of_mem_sumset hm (reflect_mem hu) hg
  · rintro ⟨⟨lo, hi⟩, excluded⟩
    by_cases half : 2*u ≤ L*(2*m+1)
    · exact lower_half hm hL lo half (fun hg => excluded (Or.inl hg))
    · apply reflect_mem_iff.mp
      exact lower_half hm hL (sub_nonneg.mpr hi) (by omega) (fun hg => excluded (Or.inr hg))

/-- Part 4. Exactly one of v and its reflection across the gap interval
belongs to the triangle. Both endpoints are included. -/
theorem gap_reflection_iff {m v : ℤ} (hm : 2 ≤ m) (hv : v ∈ Set.Icc (0 : ℤ) (m^2-m-1)) :
    v ∈ gapTriangle m ↔ (m^2-m-1)-v ∉ gapTriangle m := by
  let a := v/m
  let b := v%m
  have hm0 : 0 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have val : v = a*m+b := euclidean_repr v m
  have ha : 0 ≤ a := Int.ediv_nonneg hv.1 hm0
  have hb : 0 ≤ b := Int.emod_nonneg v hmpos.ne'
  have hbm : b < m := Int.emod_lt_of_pos v hmpos
  have htop : a ≤ m-2 := by
    by_contra h
    have step := mul_le_mul_of_nonneg_right (show m-1 ≤ a by omega) hm0
    nlinarith only [hv.2, val, hb, step]
  have reflected : (m^2-m-1)-v = (m-2-a)*m+(m-1-b) := by rw [val]; ring
  rw [mem_gap_iff_digits val ha hb hbm,
    mem_gap_iff_digits reflected (by omega) (by omega) (by omega)]
  omega

/-- Part 5. The short-length restriction keeps s below m, making the
digits of a hypothetical reflected gap unique. -/
theorem short_sum_reflection_not_gap {m L u : ℤ} (hm : 2 ≤ m) (hL : 0 ≤ L ∧ L ≤ m-1)
    (hu : u ∈ sumset m L) : (2*m^2-1)-u ∉ gapTriangle m := by
  obtain ⟨q, s, val, _, _, lo, hi⟩ := mem_sumset_iff.mp hu
  have hs : 0 ≤ s := (le_max_left 0 (q-L)).trans lo
  have hsL := hi.trans (min_le_right q L)
  have diff := (le_max_right 0 (q-L)).trans lo
  rintro ⟨a, b, ha, ha', hab, hb, eq⟩
  have repr : q*m+s = (2*m-1-a)*m+(m-1-b) := by nlinarith only [val, eq]
  obtain ⟨hq', hs'⟩ := digits_unique (by omega : 0 ≤ m) hs (by omega)
    (show 0 ≤ m-1-b by omega) (show m-1-b < m by omega) repr
  omega

end Bresinsky.Sumset
