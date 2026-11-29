/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.KoszulBoundary
public import Bresinsky.MonomialBasis

/-! # Weight projections on the expanded monomial and word coordinates -/

@[expose] public section

namespace Bresinsky.WeightProjection

variable {e : ℕ}

abbrev Index (g : Fin e → ℕ) := MonomialBasis.degrees g × List (Fin e)
abbrev Chains (K : Type*) [Zero K] (g : Fin e → ℕ) := Index g →₀ K

def weight (g : Fin e → ℕ) (b : Index g) : ℕ :=
  (b.1 : ℕ) + (b.2.map g).sum

/-- Deleting a vertex moves its weight from the word to the monomial. -/
theorem delete_weight (g : Fin e → ℕ) (s : MonomialBasis.degrees g)
    {i : Fin e} {w v : List (Fin e)} (hd : Koszul.Delete i w v) :
    weight g (s + MonomialBasis.generator g i, v) = weight g (s, w) := by
  have hsum : (w.map g).sum = g i + (v.map g).sum := by
    induction hd with
    | head => simp
    | tail j h ih => simp only [List.map_cons, List.sum_cons]; omega
  change (s : ℕ) + g i + (v.map g).sum = (s : ℕ) + (w.map g).sum
  omega

variable (K : Type*) [Field K] (g : Fin e → ℕ)

noncomputable def project (h : ℕ) : Chains K g →ₗ[K] Chains K g where
  toFun x := x.filter (fun b => weight g b = h)
  map_add' x y := by
    ext b
    by_cases hb : weight g b = h <;> simp [Finsupp.filter_apply, hb]
  map_smul' a x := by
    ext b
    by_cases hb : weight g b = h <;> simp [Finsupp.filter_apply, hb]

@[simp] theorem project_apply (h : ℕ) (x : Chains K g) (b : Index g) :
    project K g h x b = if weight g b = h then x b else 0 := rfl

theorem project_idempotent (h : ℕ) (x : Chains K g) :
    project K g h (project K g h x) = project K g h x := by
  ext b
  by_cases hb : weight g b = h <;> simp [hb]

theorem project_disjoint {h k : ℕ} (hne : h ≠ k) (x : Chains K g) :
    project K g h (project K g k x) = 0 := by
  ext b
  by_cases hb : weight g b = h
  · simp [hb, hne]
  · simp [hb]

noncomputable def basisWord (b : Index g) : Chains K g := Finsupp.single b 1

theorem project_basis (h : ℕ) (b : Index g) :
    project K g h (basisWord K g b) =
      if weight g b = h then basisWord K g b else 0 := by
  by_cases hb : weight g b = h
  · rw [if_pos hb]
    exact Finsupp.filter_single_of_pos (fun a => weight g a = h) hb
  · rw [if_neg hb]
    exact Finsupp.filter_single_of_neg (fun a => weight g a = h) hb

/-- In the monomial basis the coefficient Xᵢ shifts the residual
semigroup exponent by gᵢ. The order of the word supplies all signs. -/
noncomputable def boundary : Chains K g →ₗ[K] Chains K g :=
  Finsupp.linearCombination K fun b =>
    Koszul.alternate (fun i v => basisWord K g (b.1 + MonomialBasis.generator g i, v)) b.2

private theorem boundary_basis (b : Index g) :
    boundary K g (basisWord K g b) =
      Koszul.alternate (fun i v => basisWord K g (b.1 + MonomialBasis.generator g i, v)) b.2 := by
  simp [boundary, basisWord]

private theorem alternate_zero {A : Type*} [AddCommGroup A] (w : List (Fin e)) :
    Koszul.alternate (fun _ _ => (0 : A)) w = 0 := by
  induction w with
  | nil => rfl
  | cons j w ih => simpa only [Koszul.alternate, ih, sub_zero]

private theorem project_boundary_basis (h : ℕ) (b : Index g) :
    project K g h (boundary K g (basisWord K g b)) =
    boundary K g (project K g h (basisWord K g b)) := by
  rw [boundary_basis, project_basis]
  rw [show project K g h (Koszul.alternate
      (fun i v => basisWord K g (b.1 + MonomialBasis.generator g i, v)) b.2) = _ from
    Koszul.map_alternate (project K g h).toAddMonoidHom b.2 _]
  by_cases hb : weight g b = h
  · rw [if_pos hb, boundary_basis]
    apply Koszul.alternate_congr
    intro i v hv
    exact (project_basis K g h _).trans (if_pos ((delete_weight g b.1 hv).trans hb))
  · rw [if_neg hb, map_zero, ← alternate_zero b.2]
    apply Koszul.alternate_congr
    intro i v hv
    exact (project_basis K g h _).trans (if_neg (fun he => hb ((delete_weight g b.1 hv).symm.trans he)))

theorem project_commutes_boundary (h : ℕ) :
    (project K g h).comp (boundary K g) = (boundary K g).comp (project K g h) := by
  apply Finsupp.lhom_ext
  intro b a
  have he : Finsupp.single b a = a • basisWord K g b := by simp [basisWord, Finsupp.smul_single]
  rw [he]
  simp only [LinearMap.comp_apply, map_smul, project_boundary_basis]

/-- Each chain is the finite sum of its homogeneous parts. -/
theorem sum_project (x : Chains K g) :
    ∑ h ∈ x.support.image (weight g), project K g h x = x := by
  classical
  ext b
  by_cases hb : x b = 0
  · simp [Finsupp.finset_sum_apply, hb]
  · have hw : weight g b ∈ x.support.image (weight g) :=
      Finset.mem_image.mpr ⟨b, Finsupp.mem_support_iff.mpr hb, rfl⟩
    simp [Finsupp.finset_sum_apply, hw]

end Bresinsky.WeightProjection
