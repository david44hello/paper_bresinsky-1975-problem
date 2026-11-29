/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Type
import Mathlib.Data.Int.Interval

/-! # A finite palette of actual pseudo-Frobenius numbers -/

@[expose] public section

namespace Bresinsky

theorem finite_pseudoFrobenius {S : AddSubmonoid ℕ} (hc : HasConductor S) :
    {f : ℤ | IsPseudoFrobenius S f}.Finite := by
  obtain ⟨C, hC⟩ := hc
  apply (Set.finite_Icc (-(C : ℤ) - 1) (C : ℤ)).subset
  intro f hf
  have hpos : 0 < C + 1 := by omega
  obtain ⟨x, _, hx⟩ := hf.2 (C + 1) (hC _ (by omega)) hpos
  constructor
  · omega
  · by_contra! h
    exact hf.1 ⟨f.toNat, hC f.toNat (by omega), by omega⟩

noncomputable def pfPalette {S : AddSubmonoid ℕ} (hc : HasConductor S) : Finset ℤ :=
  (finite_pseudoFrobenius hc).toFinset

@[simp] theorem mem_pfPalette {S : AddSubmonoid ℕ} (hc : HasConductor S) (f : ℤ) :
    f ∈ pfPalette hc ↔ IsPseudoFrobenius S f := Set.Finite.mem_toFinset _

theorem pfPalette_card {S : AddSubmonoid ℕ} (hc : HasConductor S) :
    (pfPalette hc).card = semigroupType S :=
  (Set.ncard_eq_toFinset_card _ (finite_pseudoFrobenius hc)).symm

theorem semigroupType_pos {S : AddSubmonoid ℕ} (hc : HasConductor S) : 0 < semigroupType S := by
  have hg : ¬ IntMem S (-1) := by
    rintro ⟨n, _, heq⟩
    omega
  obtain ⟨f, hf, _⟩ := exists_pseudoFrobenius_above_gap hc hg
  rw [← pfPalette_card hc, Finset.card_pos]
  exact ⟨f, (mem_pfPalette hc f).mpr hf⟩

end Bresinsky
