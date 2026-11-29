/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.TypePalette
public import Bresinsky.MonomialBasis

/-! # Generator tests for signed pseudo-Frobenius numbers and symmetry -/

public section

namespace Bresinsky.TopTypeBasics

/-- For positive generators, checking a pseudo-Frobenius gap only requires
the generator translates. Subsequent summands stay in the semigroup. -/
theorem pf_iff_generator_translates {e : ℕ} (g : Fin e → ℕ) (hg : ∀ i, 0 < g i) (f : ℤ) :
    IsPseudoFrobenius (MonomialBasis.degrees g) f ↔
      ¬ IntMem (MonomialBasis.degrees g) f ∧ ∀ i, IntMem (MonomialBasis.degrees g) (f+g i) := by
  constructor
  · intro hf
    exact ⟨hf.1, fun i => hf.2 (g i) (MonomialBasis.generator g i).property (hg i)⟩
  · rintro ⟨hgap, hgen⟩
    refine ⟨hgap, ?_⟩
    intro s hs hpos
    suffices s = 0 ∨ IntMem (MonomialBasis.degrees g) (f+s) from this.resolve_left hpos.ne'
    clear hpos
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Or.inr (hgen i)
    | zero => exact Or.inl rfl
    | add a b ha hb ia ib =>
      rcases ia with rfl | ha'
      · simpa only [zero_add] using ib
      · right
        simpa only [Nat.cast_add, add_assoc] using
          intMem_add ha' (show IntMem (MonomialBasis.degrees g) (b : ℤ) from ⟨b,hb,rfl⟩)

/-- Given the actual Frobenius gap, type one is equivalent to signed symmetry. -/
theorem symmetry_iff_type_one {S : AddSubmonoid ℕ} {F : ℤ} (hc : HasConductor S)
    (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F) : SymmetricAt S F ↔ semigroupType S = 1 := by
  constructor
  · exact SymmetricAt.type_eq_one
  · intro ht
    have pfF : IsPseudoFrobenius S F := by
      refine ⟨hF.1, ?_⟩
      intro t _ hpos
      by_contra hgap
      have hle := hF.2 (show F+(t : ℤ) ∈ {z | ¬ IntMem S z} from hgap)
      omega
    have only (f : ℤ) (hf : IsPseudoFrobenius S f) : f = F := by
      have one := (pfPalette_card hc).trans ht
      exact Finset.card_le_one.mp one.le f ((mem_pfPalette hc f).mpr hf)
        F ((mem_pfPalette hc F).mpr pfF)
    intro z
    constructor
    · intro hz hcomp
      exact hF.1 ((show z+(F-z)=F by omega) ▸ intMem_add hz hcomp)
    · intro hcomp
      by_contra hz
      obtain ⟨f, hf, s, hs, eq⟩ := exists_pseudoFrobenius_above_gap hc hz
      have := only f hf
      exact hcomp ⟨s,hs,by omega⟩

end Bresinsky.TopTypeBasics
