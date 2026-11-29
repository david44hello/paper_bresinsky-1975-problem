/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Type
import Mathlib.Tactic.Linarith

/-! # Symmetry from complementary representatives in every residue class -/

public section

namespace Bresinsky

private theorem intMem_nonneg_multiple {S : AddSubmonoid ℕ} {g : ℕ}
    (hg : g ∈ S) (k : ℤ) (hk : 0 ≤ k) : IntMem S (k * (g : ℤ)) := by
  lift k to ℕ using hk
  refine ⟨k * g, ?_, by simp⟩
  simpa [nsmul_eq_mul] using S.nsmul_mem hg k

/-- The residue-pair criterion in Section 3. All differences take place
in the integers. Divisibility of w−z says the two represent the same
residue class modulo g. The conclusion also applies to negative gaps. -/
theorem symmetry_of_paired_residues {S : AddSubmonoid ℕ} {g wMax : ℕ} (hg : g ∈ S)
    (gap : ¬ IntMem S ((wMax : ℤ) - g))
    (pairs : ∀ z : ℤ, ∃ w ∈ S, ∃ v ∈ S, w + v = wMax ∧ (g : ℤ) ∣ (w : ℤ) - z) :
    SymmetricAt S ((wMax : ℤ)-g) ∧ IsGreatest {z : ℤ | ¬ IntMem S z} ((wMax : ℤ)-g) := by
  suffices sym : SymmetricAt S ((wMax : ℤ)-g) from ⟨sym, sym.greatest_gap⟩
  intro z
  constructor
  · intro hz hcomp
    apply gap
    simpa using intMem_add hz hcomp
  · intro hcomp
    by_contra hz
    obtain ⟨w, hw, v, hv, hsum, t, heq⟩ := pairs z
    have ht : 0 < t := by
      by_contra! hn
      have hmul := intMem_nonneg_multiple hg (-t) (by omega)
      have hmem := intMem_add (show IntMem S (w : ℤ) from ⟨w, hw, rfl⟩) hmul
      apply hz
      convert hmem using 1 <;> linarith only [heq]
    have hsum' : (w : ℤ) + v = wMax := by exact_mod_cast hsum
    have hmul := intMem_nonneg_multiple hg (t-1) (by omega)
    have hmem := intMem_add (show IntMem S (v : ℤ) from ⟨v, hv, rfl⟩) hmul
    apply hcomp
    convert hmem using 1 <;> linarith only [heq, hsum']

end Bresinsky
