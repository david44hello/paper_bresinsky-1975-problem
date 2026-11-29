/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.RFGood

/-! # Row factorizations of complementary pseudo-Frobenius numbers -/

@[expose] public noncomputable section

namespace Bresinsky.RFRows

open RFGood
abbrev V := Fin 5
abbrev Matrix := V → V → ℕ

/-- The nonnegative row represents f+gᵢ. Subtracting gᵢ restores the
diagonal coefficient −1 of a row-factorization matrix. -/
def Row (g : V → ℕ) (f : ℤ) (i : V) (r : V → ℕ) : Prop :=
  (weightedDegree g r : ℤ) = f + g i

def Represents (g : V → ℕ) (f : ℤ) (A : Matrix) : Prop := ∀ i, Row g f i (A i)

theorem exists_matrix (g : V → ℕ) (hg : ∀ i, 0 < g i) {f : ℤ}
    (hf : IsPseudoFrobenius (semigroup g) f) : ∃ A, Represents g f A := by
  have row (i : V) : ∃ r, Row g f i r := by
    obtain ⟨n, hn, he⟩ := hf.2 (g i) (AddSubmonoid.subset_closure ⟨i, rfl⟩) (hg i)
    obtain ⟨r, hr⟩ := (mem_closure_iff_weightedDegree g).mp hn
    exact ⟨r, (congrArg (fun k : ℕ => (k : ℤ)) hr).trans he⟩
  exact ⟨fun i => (row i).choose, fun i => (row i).choose_spec⟩

theorem residual (g : V → ℕ) {f : ℤ} {i j : V} {r : V → ℕ}
    (hr : Row g f i r) (hj : j ∈ factorSupport r) :
    IntMem (semigroup g) (f + g i - g j) := by
  let x : FactorFiber g (weightedDegree g r) := ⟨r, rfl⟩
  have hx := residual_mem_of_support x hj
  exact (show ((weightedDegree g r : ℕ) : ℤ) - g j = f + g i - g j from
    congrArg (fun z : ℤ => z-g j) hr) ▸ hx

theorem diagonal_absent (g : V → ℕ) {f : ℤ} (hf : ¬ IntMem (semigroup g) f)
    {i : V} {r : V → ℕ} (hr : Row g f i r) : i ∉ factorSupport r := by
  intro hi
  exact hf (by simpa using residual g hr hi)

theorem cross_exclusion (g : V → ℕ) {F f : ℤ} (gap : ¬ IntMem (semigroup g) F)
    {i j : V} {r s : V → ℕ} (hr : Row g f i r) (hs : Row g (F-f) j s)
    (hj : j ∈ factorSupport r) : i ∉ factorSupport s := by
  intro hi
  have h := intMem_add (residual g hr hj) (residual g hs hi)
  exact gap ((show f+g i-g j + (F-f+g j-g i) = F by omega) ▸ h)

/-- A row with at most one positive coefficient gives one of the ordered
pairs counted in RFGood. Allowing the coefficient zero also handles an empty row. -/
theorem two_le_row (g : V → ℕ) {f : ℤ} (hf : ¬ IntMem (semigroup g) f)
    (hbad : ¬ Pure g f) {i : V} {r : V → ℕ} (hr : Row g f i r) :
    2 ≤ (factorSupport r).card := by
  classical
  by_contra! hsmall
  have diag := diagonal_absent g hf hr
  have pick : ∃ j : V, i ≠ j ∧ ∀ k ∈ factorSupport r, k = j := by
    by_cases hne : (factorSupport r).Nonempty
    · obtain ⟨j, hj⟩ := hne
      exact ⟨j, fun h => diag (h.symm ▸ hj), fun k hk =>
        Finset.card_le_one.mp (by omega : (factorSupport r).card ≤ 1) k hk j hj⟩
    · obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj.symm, fun k hk => (hne ⟨k, hk⟩).elim⟩
  obtain ⟨j, hij, huniq⟩ := pick
  have he : r = Pi.single j (r j) := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp
    · have hn : k ∉ factorSupport r := fun hk => hkj (huniq k hk)
      simpa [Pi.single_apply, hkj, Ne.symm hkj] using hn
  have hw : weightedDegree g r = r j * g j := by
    calc
      weightedDegree g r = weightedDegree g (Pi.single j (r j)) := congrArg (weightedDegree g) he
      _ = _ := by simp [weightedDegree, Pi.single_apply, ite_mul]
  apply hbad
  refine ⟨i, j, hij, r j, ?_⟩
  exact hr.symm.trans (by exact_mod_cast hw)

end Bresinsky.RFRows
