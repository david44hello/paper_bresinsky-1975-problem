/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.KoszulBoundary
public import Mathlib.Data.Finsupp.Order

/-! # The contraction of an augmented simplex on a nonempty ordered support -/

@[expose] public section
noncomputable section
namespace Bresinsky.Koszul

variable {ι : Type*} [LinearOrder ι]
variable {K : Type*} [CommRing K]

theorem map_alternate_linear {R A B : Type*} [Semiring R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (T : A →ₗ[R] B) (w : List ι) (f : ι → List ι → A) :
    T (alternate f w) = alternate (fun j u => T (f j u)) w := map_alternate T.toAddMonoidHom w f

noncomputable def simplexCone (K : Type*) [CommRing K] (a : ι) : Words K ι →ₗ[K] Words K ι :=
  Finsupp.linearCombination K (fun w => if a ∈ w then 0 else face K (a::w))

@[simp] theorem simplexCone_face (a : ι) (w : List ι) :
    simplexCone K a (face K w) = if a ∈ w then 0 else face K (a::w) := by
  simp [simplexCone, face]

theorem simplexCone_prefix (a : ι) (z : Words K ι) : simplexCone K a («prefix» K a z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁,ih₂]
  | single w c => rw [single_eq_smul_face c w]; simp only [map_smul, prefix_face, simplexCone_face,
      List.mem_cons_self, if_true, smul_zero]

theorem simplexBoundary_face (w : List ι) :
    boundary (fun _ : ι => (1 : K)) (face K w) = alternate (fun _ u => face K u) w := by
  simp [boundary_face]

theorem simplexCone_boundary_of_notMem (a : ι) (w : List ι) (ha : a ∉ w) :
    simplexCone K a (boundary (fun _ : ι => (1 : K)) (face K w)) =
      «prefix» K a (boundary (fun _ : ι => (1 : K)) (face K w)) := by
  rw [simplexBoundary_face, map_alternate_linear, map_alternate_linear]
  apply alternate_congr
  intro i u hu
  simp [show a ∉ u from fun h ↦ ha (hu.sublist.subset h)]

/-- Holds in degree zero (the empty face) as well as in positive degrees. -/
theorem simplex_homotopy (a : ι) (w : List ι) (hs : w.Pairwise (· < ·))
    (hmin : ∀ i ∈ w, a ≤ i) :
    boundary (fun _ : ι => (1 : K)) (simplexCone K a (face K w)) +
      simplexCone K a (boundary (fun _ : ι => (1 : K)) (face K w)) = face K w := by
  by_cases ha : a ∈ w
  · cases w with
    | nil => simp at ha
    | cons i w =>
      obtain ⟨hlt, _⟩ := List.pairwise_cons.mp hs
      have he : i = a := by
        rcases List.mem_cons.mp ha with h | h
        · exact h.symm
        · exact False.elim ((not_lt_of_ge (hmin i (by simp))) (hlt a h))
      subst i
      have hnot : a ∉ w := fun h ↦ (lt_irrefl a) (hlt a h)
      rw [simplexCone_face, if_pos ha, map_zero, zero_add, boundary_cons,
        one_smul, map_sub, simplexCone_prefix, sub_zero, simplexCone_face, if_neg hnot]
  · rw [simplexCone_face, if_neg ha, boundary_cons, one_smul,
      simplexCone_boundary_of_notMem a w ha, sub_add_cancel]

/-- Multidegree of a wedge basis word; this counts occurrences even on the
ambient (unrestricted) word module. -/
def content : List ι → (ι →₀ ℕ)
  | [] => 0
  | i :: w => Finsupp.single i 1 + content w

theorem Delete.content_eq {i : ι} {w u} (h : Delete i w u) :
    content w = Finsupp.single i 1 + content u := by
  induction h with
  | head => rfl
  | tail j h ih => simp only [content, ih]; ac_rfl

theorem content_pos_iff (w : List ι) (i : ι) : 0 < content w i ↔ i ∈ w := by
  induction w with
  | nil => simp [content]
  | cons j w ih =>
    by_cases hij : j = i
    · subst j; simp [content] <;> omega
    · simp [content, Finsupp.single_apply, hij, Ne.symm hij, ih]

theorem content_cons_le {w : List ι} {a : ι} {α : ι →₀ ℕ} (hw : content w ≤ α)
    (hnot : a ∉ w) (ha : 0 < α a) : content (a::w) ≤ α := by
  intro i
  by_cases h : i = a
  · subst i
    have hz : content w a = 0 := by
      have := (content_pos_iff w a).not.mpr hnot
      omega
    simp [content, hz]; omega
  · simpa [content, Finsupp.single_apply, Ne.symm h] using hw i

end Bresinsky.Koszul
end
