/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CubeCover
public import Bresinsky.Type

/-! # Symmetry and the exact Frobenius number of the cube family -/

@[expose] public section
namespace Bresinsky

private theorem intMem_box (m : ℕ) {L r p q : ℤ} (h : CubeCover.Fits L r p q) :
    IntMem (H8 m) (CubeCover.value m L r p q) := by
  obtain ⟨hr, hrL, hp, hpL, hq, hqL⟩ := h
  lift L to ℕ using (show 0 ≤ L by omega)
  lift r to ℕ using hr
  lift p to ℕ using hp
  lift q to ℕ using hq
  exact ⟨_, box_mem m L r p q (by exact_mod_cast hrL) (by exact_mod_cast hpL)
    (by exact_mod_cast hqL), by simp [boxValue, CubeCover.value, base, layer]⟩

private theorem intMem_base_multiple (m : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    IntMem (H8 m) (t*(base m : ℤ)) := by
  lift t to ℕ using ht
  refine ⟨t * base m, ?_, by push_cast; rfl⟩
  simpa [nsmul_eq_mul] using (H8 m).nsmul_mem (show base m ∈ H8 m from gen_mem m 0) t

theorem H8_symmetricAt {m : ℕ} (hm : 2 ≤ m) : SymmetricAt (H8 m) (cubeF m) := by
  have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have castF : (cubeF m : ℤ) = 4*(m:ℤ)^4+12*m^3+11*m^2+m-1 := by
    unfold cubeF; push_cast [Nat.cast_sub (show 1 ≤ 4*m^4+12*m^3+11*m^2+m by omega)]; ring
  have castA : (base m : ℤ) = (m:ℤ)*(m+1)*(2*m+3) := by simp [base]
  have gap : ¬ IntMem (H8 m) (cubeF m) := by
    rintro ⟨n, hn, h⟩
    exact cubeF_not_mem hm ((show n = cubeF m by exact_mod_cast h) ▸ hn)
  intro z
  constructor
  · intro hz hc
    apply gap
    simpa using intMem_add hz hc
  · intro hc
    by_contra hz
    apply hc
    obtain ⟨L,r,p,q,L',r',p',q',t,hb,hb',hs,hw⟩ := CubeCover.residue_boxes m z hmZ
    rw [← castA] at hw hs
    rw [← castF] at hs
    have hwH := intMem_box m hb
    have hwH' := intMem_box m hb'
    have ht : 0 < t := by
      by_contra! ht
      have hmul := intMem_base_multiple m (show 0 ≤ -t by omega)
      have h := intMem_add hwH hmul
      apply hz
      convert h using 1
      linarith
    have hmul := intMem_base_multiple m (show 0 ≤ t-1 by omega)
    convert intMem_add hwH' hmul using 1
    linarith

/-- Focused Theorem 1.1(2), including signed gap symmetry, exact Frobenius
number, and type one in the pseudo-Frobenius definition. -/
theorem H8_symmetric_frobenius_type {m : ℕ} (hm : 2 ≤ m) :
    SymmetricAt (H8 m) (cubeF m) ∧ IsGreatest {z : ℤ | ¬ IntMem (H8 m) z} (cubeF m : ℤ) ∧
      semigroupType (H8 m) = 1 := by
  have hs := H8_symmetricAt hm
  exact ⟨hs, hs.greatest_gap, hs.type_eq_one⟩

end Bresinsky
