/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Family
public import Bresinsky.GluingPresentation

/-! # The exact presentation increment and unboundedness in Theorem 1.1 -/

@[expose] public section
namespace Bresinsky

theorem family_presentationNumber_step {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    presentationNumber (gluedGen m (r+1)) = presentationNumber (gluedGen m r)+1 := by
  have hd := gluingFactor_mem hm r
  rw [← family_generates hm r, AddSubmonoid.mem_closure_range_iff_of_fintype] at hd
  obtain ⟨v, hv⟩ := hd
  exact GluingPresentation.presentationNumber_cons (gluedGen_positive hm r) (gluingFactor_odd m r)
    (v := v) (by simpa [weightedDegree, nsmul_eq_mul] using hv.symm)

theorem family_presentationNumber {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    presentationNumber (gluedGen m r) = presentationNumber (gen m) + r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [family_presentationNumber_step hm, ih]; omega

/-- With e = 8 + r, the lower bound m + e − 9 is m − 1 + r. -/
theorem family_presentationNumber_lower {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    m-1+r ≤ presentationNumber (gluedGen m r) := by
  rw [family_presentationNumber hm]
  exact Nat.add_le_add_right (H8_presentationNumber_lower m) r

/-- All parts of the focused paper's main family theorem, for the specified
cube and its r-th odd gluing. The embedding dimension is e = 8+r. -/
theorem focused_theorem_1_1 {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ({x : ℕ | x ∉ H8 m}.Finite ∧ (atoms (H8 m)).ncard = 8) ∧
    (SymmetricAt (H8 m) (cubeF m) ∧ IsGreatest {z : ℤ | ¬ IntMem (H8 m) z} (cubeF m : ℤ) ∧
      semigroupType (H8 m) = 1) ∧
    m-1 ≤ presentationNumber (gen m) ∧
    ({x : ℕ | x ∉ gluedFamily m r}.Finite ∧ (atoms (gluedFamily m r)).ncard = 8+r ∧
      SymmetricAt (gluedFamily m r) (familyFrobenius m r) ∧ semigroupType (gluedFamily m r) = 1) ∧
    presentationNumber (gluedGen m r) = presentationNumber (gen m)+r ∧
    m-1+r ≤ presentationNumber (gluedGen m r) :=
  ⟨H8_numerical_edim_eight hm, H8_symmetric_frobenius_type hm, H8_presentationNumber_lower m,
    family_numerical_symmetric_edim hm r, family_presentationNumber hm r, family_presentationNumber_lower hm r⟩

/-- At every fixed embedding dimension e ≥ 8, examples of arbitrarily large
minimal presentation cardinality occur among symmetric numerical semigroups. -/
theorem symmetric_presentation_unbounded {e : ℕ} (he : 8 ≤ e) (B : ℕ) :
    ∃ (S : AddSubmonoid ℕ) (g : Fin e → ℕ) (F : ℤ),
      {x : ℕ | x ∉ S}.Finite ∧ Function.Injective g ∧
      AddSubmonoid.closure (Set.range g) = S ∧ atoms S = Set.range g ∧
      (atoms S).ncard = e ∧ SymmetricAt S F ∧ B < presentationNumber g := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le he
  let m := B+2
  have hm : 2 ≤ m := by dsimp [m]; omega
  refine ⟨gluedFamily m r, gluedGen m r, familyFrobenius m r, family_cofinite hm r,
    gluedGen_injective hm r, family_generates hm r, family_atoms hm r, family_edim hm r,
    family_symmetric hm r, ?_⟩
  have := family_presentationNumber_lower hm r
  dsimp only [m] at *; omega

end Bresinsky
