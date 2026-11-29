/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Obtaining the signed row forms from actual pseudo-Frobenius complements -/

@[expose] public section

namespace Bresinsky

open StepBounds (Row)
open MixedRules (Coeff aForm)
open Antitone (reverseForm)

/-- A factorization of the complement has zero coefficients at both
subtracted generators. All arithmetic involving the gap is signed. -/
theorem pfComplement_coefficients {e h : ℕ} (g : Fin e → ℕ) {i j : Fin e} {f : ℤ}
    (hc : PFComplement (AddSubmonoid.closure (Set.range g)) h (g i) (g j) f) :
    ∃ w : Fin e → ℕ, (weightedDegree g w : ℤ) = f - h + g i + g j ∧ w i = 0 ∧ w j = 0 := by
  obtain ⟨s, hs, he⟩ := hc.mem
  obtain ⟨w, hw⟩ := (mem_closure_iff_weightedDegree g).mp hs
  let v : FactorFiber g s := ⟨w, hw⟩
  have zero_at (k : Fin e) (gap : ¬ IntMem (AddSubmonoid.closure (Set.range g))
      (f - h + g i + g j - g k)) : w k = 0 := by
    by_contra! ht
    have hmem := residual_mem_of_support v ((mem_factorSupport ..).mpr (show 0 < w k by omega))
    exact gap (he ▸ hmem)
  exact ⟨w, by rw [hw, he], zero_at i hc.sub_left_gap, zero_at j hc.sub_right_gap⟩

private theorem int_weight_five (n w : Fin 5 → ℕ) :
    (weightedDegree n w : ℤ) =
      (w 0 : ℤ)*n 0 + (w 1 : ℤ)*n 1 + (w 2 : ℤ)*n 2 + (w 3 : ℤ)*n 3 + (w 4 : ℤ)*n 4 := by
  simp [weightedDegree, Fin.sum_univ_succ, add_assoc]

/-- The u and p forms use a factorization of the actual complement chosen
for columns zero and z. Their fifth entries are its true fifth coefficients. -/
theorem pf_forward_form {n : Fin 5 → ℕ} (r : Row n) {z t : Fin 5}
    (cols : Antitone.Columns z t) {f : ℤ}
    (hc : PFComplement (AddSubmonoid.closure (Set.range n)) r.h (n 0) (n z) f) :
    ∃ c : Coeff, f = aForm r z t c := by
  obtain ⟨w, hw, hw0, hwz⟩ := pfComplement_coefficients n hc
  refine ⟨⟨w 1, w t, w 4⟩, ?_⟩
  rw [int_weight_five] at hw
  have hr := r.left_eq
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [hw0, hwz] at hw <;> dsimp [aForm] <;> linarith only [hw, hr]

/-- The q and v forms use columns one and z; their surviving first-block
coefficient is at index zero. -/
theorem pf_reverse_form {n : Fin 5 → ℕ} (r : Row n) {z t : Fin 5}
    (cols : Antitone.Columns z t) {f : ℤ}
    (hc : PFComplement (AddSubmonoid.closure (Set.range n)) r.h (n 1) (n z) f) :
    ∃ c : Coeff, f = reverseForm r z t c := by
  obtain ⟨w, hw, hw1, hwz⟩ := pfComplement_coefficients n hc
  refine ⟨⟨w 0, w t, w 4⟩, ?_⟩
  rw [int_weight_five] at hw
  have hr := r.left_eq
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [hw1, hwz] at hw <;> dsimp [reverseForm] <;> linarith only [hw, hr]

end Bresinsky
