/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.FiveStatements
public import Bresinsky.Atoms
public import Mathlib.Data.Finset.Sort

/-! # Five generators from the intrinsic embedding dimension -/

@[expose] public section

namespace Bresinsky

/-- The hypotheses of Theorem 1.3 furnish the ordered tuple used in its
support argument, for every numerical semigroup of embedding dimension five. -/
theorem exists_fiveSystem (S : AddSubmonoid ℕ) (hcof : {n : ℕ | n ∉ S}.Finite)
    (hdim : (atoms S).ncard = 5) : ∃ g : Fin 5 → ℕ, FiveSystem S g := by
  classical
  have hf : (atoms S).Finite := by
    by_contra hinf
    have hz := Set.Infinite.ncard (show (atoms S).Infinite from hinf)
    omega
  have hc : hf.toFinset.card = 5 := (Set.ncard_eq_toFinset_card _ hf).symm.trans hdim
  let g := hf.toFinset.orderEmbOfFin hc
  have hgen : Set.range g = atoms S := by
    rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
  exact ⟨g, hcof, g.strictMono, by rw [hgen, closure_atoms], hgen.symm⟩

end Bresinsky
