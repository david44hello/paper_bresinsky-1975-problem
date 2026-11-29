/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Sumset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The residue representatives for the four horizontal offsets -/

@[expose] public section

namespace Bresinsky.ResidueDecomposition

open Sumset (sumset gapTriangle)

def representatives (m : ℤ) : Set ℤ :=
  {d | (∃ c : ℤ, 0 ≤ c ∧ c ≤ m ∧ d = c*(m+1)) ∨
       (∃ q : ℤ, 1 ≤ q ∧ q ≤ m ∧ d = q*m)}

theorem bounds {m d : ℤ} (hm : 2 ≤ m) (hd : d ∈ representatives m) :
    0 ≤ d ∧ d ≤ m*(m+1) := by
  rcases hd with ⟨c, hc, hcm, rfl⟩ | ⟨q, hq, hqm, rfl⟩
  · exact ⟨mul_nonneg hc (by omega), mul_le_mul_of_nonneg_right hcm (by omega)⟩
  · exact ⟨mul_nonneg (by omega) (by omega),
      (mul_le_mul_of_nonneg_right hqm (by omega : 0 ≤ m)).trans
        (mul_le_mul_of_nonneg_left (by omega) (by omega))⟩

theorem reflected {m d : ℤ} (hd : d ∈ representatives m) :
    m*(m+1)-d ∈ representatives m := by
  rcases hd with ⟨c, hc, hcm, rfl⟩ | ⟨q, hq, hqm, rfl⟩
  · exact Or.inl ⟨m-c, by omega, by omega, by ring⟩
  · exact Or.inr ⟨m+1-q, by omega, by omega, by ring⟩

private def decode (m v : ℤ) := if 0 ≤ v then v*(m+1) else (-v)*m

private theorem encode_mem {m d : ℤ} (hm : 2 ≤ m) (hd : d ∈ representatives m) :
    ∃ v t : ℤ, -m ≤ v ∧ v ≤ m ∧ d = decode m v ∧ 2*d = t*(2*m+1)+v := by
  rcases hd with ⟨c, hc, hcm, rfl⟩ | ⟨q, hq, hqm, rfl⟩
  · exact ⟨c, c, by omega, hcm, by simp [decode, hc], by ring⟩
  · exact ⟨-q, q, by omega, by omega, by simp [decode, show ¬ q ≤ 0 by omega], by ring⟩

private theorem label_unique {m v w k : ℤ} (hm : 2 ≤ m)
    (hv : -m ≤ v ∧ v ≤ m) (hw : -m ≤ w ∧ w ≤ m) (he : v-w = k*(2*m+1)) :
    v = w := by
  have hp : 0 ≤ 2*m+1 := by omega
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hp
    rw [← he] at this
    linarith [hv.1, hw.2]
  · simp at he
    omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hp
    rw [← he] at this
    linarith [hv.2, hw.1]

private theorem length_unique {m u L M : ℤ} (hm : 2 ≤ m)
    (hL : L*(2*m+1)-u ∈ representatives m) (hM : M*(2*m+1)-u ∈ representatives m) :
    L = M := by
  obtain ⟨v,t,hv,hv',ev,et⟩ := encode_mem hm hL
  obtain ⟨w,s,hw,hw',ew,es⟩ := encode_mem hm hM
  have eq := label_unique (k := 2*(L-M)-t+s) hm ⟨hv,hv'⟩ ⟨hw,hw'⟩ (by linear_combination es-et)
  rw [eq] at ev
  have hmul : L*(2*m+1) = M*(2*m+1) := by linarith only [ev,ew]
  exact mul_right_cancel₀ (by omega : 2*m+1 ≠ 0) hmul

/-- Choosing the centered remainder of −2u gives the representative of −u.
The equation uses integer multiples and also covers negative u. -/
theorem unique_length (m u : ℤ) (hm : 2 ≤ m) :
    ∃! L : ℤ, L*(2*m+1)-u ∈ representatives m := by
  let N := 2*m+1
  let v := (-2*u+m)%N-m
  let q := (-2*u+m)/N
  have hp : 0 < N := by dsimp [N]; omega
  have lo := Int.emod_nonneg (-2*u+m) hp.ne'
  have hi := Int.emod_lt_of_pos (-2*u+m) hp
  have hv : -m ≤ v ∧ v ≤ m := by dsimp [v,N] at *; omega
  have eq : v + N*q = -2*u := by
    have := Int.emod_add_mul_ediv (-2*u+m) N
    dsimp [v,q]
    omega
  have hex : ∃ L : ℤ, L*N-u ∈ representatives m := by
    by_cases hv0 : 0 ≤ v
    · refine ⟨-u-q*(m+1), Or.inl ⟨v, hv0, hv.2, ?_⟩⟩
      dsimp [N] at eq ⊢
      linear_combination -(m+1)*eq
    · refine ⟨u+q*m, Or.inr ⟨-v, by omega, by omega, ?_⟩⟩
      dsimp [N] at eq ⊢
      linear_combination m*eq
  obtain ⟨L, hL⟩ := hex
  exact ⟨L, hL, fun M hM => length_unique hm hM hL⟩

/-- The elements form a complete residue system modulo 2m+1. -/
theorem complete_residue_system (m z : ℤ) (hm : 2 ≤ m) :
    ∃! d : ℤ, d ∈ representatives m ∧ (2*m+1) ∣ d-z := by
  obtain ⟨L, hL, hu⟩ := unique_length m (-z) hm
  refine ⟨L*(2*m+1)-(-z), ?_, ?_⟩
  · exact ⟨hL, L, by ring⟩
  rintro d ⟨hd, k, he⟩
  have hk : d = k*(2*m+1)-(-z) := by linear_combination he
  rw [hk] at hd ⊢
  rw [hu k hd]

/-- The gap-triangle exclusion places a nonnegative u in the sumset at
its unique length. This is the membership assertion of the residue lemma. -/
theorem mem_sumset_of_residue {m u L : ℤ} (hm : 2 ≤ m) (hu : 0 ≤ u)
    (hg : u ∉ gapTriangle m) (hd : L*(2*m+1)-u ∈ representatives m) :
    0 ≤ L ∧ u ∈ sumset m L := by
  have hd0 := (bounds hm hd).1
  have hL : 0 ≤ L := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn (show 0 < 2*m+1 by omega)
    omega
  refine ⟨hL, ?_⟩
  rcases hd with ⟨c, hc, hcm, he⟩ | ⟨q, hq, hqm, he⟩
  · by_cases hcl : c ≤ L
    · exact ⟨0,c,0,L-c,by omega,hc,by omega,by omega,by omega,by linear_combination -he⟩
    · exfalso
      apply hg
      let a := 2*L-c-1
      let b := m+L-c
      have hu' : u = a*m+b := by dsimp [a,b]; linear_combination -he
      have hb : 0 ≤ b ∧ b < m := by dsimp [b]; omega
      have ha : 0 ≤ a := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (show 0 ≤ m by omega)
        linarith only [this, hb.2, hu, hu']
      exact ⟨a,b,ha,by dsimp [a]; omega,by dsimp [a,b]; omega,by omega,hu'⟩
  · by_cases hql : q ≤ L
    · exact ⟨0,0,q,L-q,by omega,by omega,by omega,by omega,by omega,by linear_combination -he⟩
    · exfalso
      apply hg
      let a := 2*L-q
      have hu' : u = a*m+L := by dsimp [a]; linear_combination -he
      have ha : 0 ≤ a := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (show 0 ≤ m by omega)
        linarith only [this, show L < m by omega, hu, hu']
      exact ⟨a,L,ha,by dsimp [a]; omega,by dsimp [a]; omega,by omega,hu'⟩

end Bresinsky.ResidueDecomposition
