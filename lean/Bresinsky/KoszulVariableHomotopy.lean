/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.KoszulSimplex
public import Bresinsky.Family

/-! # Multiplication by the first variable on ordered Koszul chains

The first vertex can be inserted at the front of every face omitting it.
Its cone operator contracts multiplication by its coefficient. Every odd
gluing parameter of the cube family contains that first generator.
-/

public noncomputable section

namespace Bresinsky.Koszul

variable {A ι : Type*} [CommRing A] [LinearOrder ι]

private theorem cone_boundary_omit (x : ι → A) (a : ι) (w : List ι) (ha : a ∉ w) :
    simplexCone A a (boundary x (face A w)) = «prefix» A a (boundary x (face A w)) := by
  rw [boundary_face]
  rw [map_alternate_linear, map_alternate_linear]
  apply alternate_congr
  intro i u hu
  have hnot : a ∉ u := fun h => ha (hu.sublist.subset h)
  simp only [map_smul, simplexCone_face, if_neg hnot, prefix_face]

/-- The weighted homotopy identity holds also on the empty word. -/
theorem variable_homotopy_face (x : ι → A) (a : ι) (w : List ι) (hs : w.Pairwise (· < ·))
    (hmin : ∀ i ∈ w, a ≤ i) :
    boundary x (simplexCone A a (face A w)) + simplexCone A a (boundary x (face A w)) =
      x a • face A w := by
  by_cases ha : a ∈ w
  · cases w with
    | nil => simp at ha
    | cons i w =>
      have hlt := (List.pairwise_cons.mp hs).1
      have he : i = a := by
        rcases List.mem_cons.mp ha with he | ht
        · exact he.symm
        · exact ((not_lt_of_ge (hmin i (by simp))) (hlt a ht)).elim
      subst i
      have hnot : a ∉ w := fun h => (lt_irrefl a) (hlt a h)
      rw [simplexCone_face, if_pos ha, map_zero, zero_add, boundary_cons, map_sub,
        simplexCone_prefix, sub_zero, map_smul, simplexCone_face, if_neg hnot]
  · rw [simplexCone_face, if_neg ha, boundary_cons, cone_boundary_omit x a w ha, sub_add_cancel]

/-- On the actual ordered chains of any positive arity, multiplication by
the first coefficient is null-homotopic. -/
theorem first_variable_homotopy {e n : ℕ} (x : Fin (e+1) → A)
    {z : Words A (Fin (e+1))} (hz : z ∈ chains A (Fin (e+1)) n) :
    boundary x (simplexCone A (0 : Fin (e+1)) z) +
      simplexCone A (0 : Fin (e+1)) (boundary x z) = x 0 • z := by
  apply supported_induction hz
    (fun t => boundary x (simplexCone A 0 t) + simplexCone A 0 (boundary x t) = x 0 • t)
  · simp
  · intro a b ha hb
    simp only [map_add, smul_add]
    rw [add_add_add_comm, ha, hb]
  · intro w hw c
    rw [single_eq_smul_face c w]
    simp only [map_smul, ← smul_add, variable_homotopy_face x 0 w hw.1 (fun i _ => Fin.zero_le i)]
    exact smul_comm c (x 0) _

end Bresinsky.Koszul

namespace Bresinsky

/-- At the base step d is g₀+g₃. At every later step g₀ is the previous
odd gluing parameter and the remaining summand is the doubled old minimum. -/
theorem gluingFactor_sub_first {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ∃ q ∈ gluedFamily m r, gluingFactor m r = gluedGen m r 0 + q := by
  cases r with
  | zero =>
    refine ⟨gen m 3, gen_mem m 3, ?_⟩
    rw [gluingFactor_zero]
    change 2 * base m + 2*m+1 = base m + (base m + 2*m+1)
    omega
  | succ r =>
    have hmin := (family_minimum_split hm r).1.1.1
    refine ⟨2 * familyMinimum m r, oddGluing_double_mem (gluingFactor m r) hmin, ?_⟩
    change gluingFactor m (r+1) = gluingFactor m r + 2 * familyMinimum m r
    exact (gluingFactor_succ m r).trans (Nat.add_comm ..)

end Bresinsky
