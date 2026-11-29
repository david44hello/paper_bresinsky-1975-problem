/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.KoszulSimplex
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # The simplex of a polynomial exponent vector

A monomial with coefficient exponent b on the word w has total exponent
b + content w. In that exponent the differential has scalar coefficients
+1 and -1. Restoring polynomial coefficients on a legal subface u takes
the remaining exponent α - content u.
-/

@[expose] public section
noncomputable section
namespace Bresinsky.Koszul

variable (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]

abbrev Poly (K ι : Type*) [Field K] := MvPolynomial ι K
abbrev polyBoundary (ι : Type*) [LinearOrder ι] :=
  boundary (MvPolynomial.X : ι → Poly K ι)

def mon (b : ι →₀ ℕ) (w : List ι) : Words (Poly K ι) ι :=
  Finsupp.single w (MvPolynomial.monomial b (1 : K))

theorem mon_scalar (b : ι →₀ ℕ) (w : List ι) (c : K) :
    Finsupp.single w (MvPolynomial.monomial b c) = c • mon K b w := by
  simp [mon, Finsupp.smul_single, MvPolynomial.smul_monomial]

/-- On a monomial, deletion transfers the removed vertex to the polynomial exponent. -/
theorem boundary_mon (b : ι →₀ ℕ) (w : List ι) :
    polyBoundary K ι (mon K b w) =
      alternate (fun i u => mon K (b + Finsupp.single i 1) u) w := by
  unfold mon
  rw [single_eq_smul_face, map_smul, boundary_face, smul_alternate]
  apply alternate_congr
  intro i u _
  rw [smul_smul]
  have he : MvPolynomial.monomial b (1 : K) * MvPolynomial.X i =
      MvPolynomial.monomial (b + Finsupp.single i 1) 1 := by
    simpa using (MvPolynomial.monomial_add_single (s := b) (n := i) (e := 1) (a := (1 : K))).symm
  rw [he]
  exact (single_eq_smul_face _ u).symm

/-- Restores the polynomial coefficient for each face at total exponent α. -/
def pack (α : ι →₀ ℕ) : Words K ι →ₗ[K] Words (Poly K ι) ι :=
  Finsupp.linearCombination K fun w ↦ mon K (α-content w) w

@[simp] theorem pack_face (α : ι →₀ ℕ) (w : List ι) :
    pack K α (face K w) = mon K (α-content w) w := by simp [pack, face]

theorem pack_total (b : ι →₀ ℕ) (w : List ι) :
    pack K (b + content w) (face K w) = mon K b w := by simp

/-- On legal faces, restoring polynomial coefficients intertwines the two boundaries. -/
theorem boundary_pack (α : ι →₀ ℕ) (w : List ι) (hw : content w ≤ α) :
    polyBoundary K ι (pack K α (face K w)) =
      pack K α (boundary (fun _ : ι => (1 : K)) (face K w)) := by
  rw [pack_face, boundary_mon, simplexBoundary_face, map_alternate_linear]
  apply alternate_congr
  intro i u hu
  rw [pack_face]
  apply congrArg (fun b : ι →₀ ℕ => mon K b u)
  ext j
  have hval := congrArg (fun p : ι →₀ ℕ ↦ p j) hu.content_eq
  have hle := hw j
  simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hval ⊢
  omega

/-- Extend a prescription on unit monomials K-linearly, first in the
polynomial coefficient and then in the word coordinate. -/
def onMonomials {V : Type*} [AddCommGroup V] [Module K V] (f : (ι →₀ ℕ) → List ι → V) :
    Words (Poly K ι) ι →ₗ[K] V :=
  Finsupp.lsum K fun w => (MvPolynomial.basisMonomials ι K).constr K (fun b => f b w)

@[simp] theorem onMonomials_mon {V : Type*} [AddCommGroup V] [Module K V]
    (f : (ι →₀ ℕ) → List ι → V) (b : ι →₀ ℕ) (w : List ι) :
    onMonomials K f (mon K b w) = f b w := by
  unfold onMonomials mon
  rw [Finsupp.lsum_single]
  exact (MvPolynomial.basisMonomials ι K).constr_basis K (fun j ↦ f j w) b

theorem monomial_induction {n : ℕ} {z : Words (Poly K ι) ι}
    (hz : z ∈ chains (Poly K ι) ι n) (P : Words (Poly K ι) ι → Prop)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u+v)) (hsmul : ∀ (c : K) u, P u → P (c • u))
    (hmon : ∀ b w, w ∈ faceSet ι n → P (mon K b w)) : P z := by
  apply supported_induction hz P h0 hadd
  intro w hw f
  induction f using MvPolynomial.induction_on' with
  | monomial b c => rw [mon_scalar]; exact hsmul _ _ (hmon b w hw)
  | add f g hf hg => simpa only [Finsupp.single_add] using hadd _ _ hf hg

/-- Choose a cone only on nonempty support. This also handles e=0. -/
def coneAt (α : ι →₀ ℕ) : Words K ι →ₗ[K] Words K ι :=
  if h : α.support.Nonempty then simplexCone K (α.support.min' h) else 0

def homotopy (ι : Type*) [LinearOrder ι] : Words (Poly K ι) ι →ₗ[K] Words (Poly K ι) ι :=
  onMonomials K fun b w => let α := b + content w; pack K α (coneAt K α (face K w))

theorem homotopy_mon (b : ι →₀ ℕ) (w : List ι) :
    homotopy K ι (mon K b w) =
      pack K (b+content w) (coneAt K (b+content w) (face K w)) := by
  exact onMonomials_mon K _ b w

theorem homotopy_boundary_mon (b : ι →₀ ℕ) (w : List ι) :
    homotopy K ι (polyBoundary K ι (mon K b w)) =
      pack K (b+content w) (coneAt K (b+content w) (boundary (fun _ : ι => (1 : K)) (face K w))) := by
  rw [boundary_mon, map_alternate_linear, simplexBoundary_face, map_alternate_linear,
    map_alternate_linear]
  apply alternate_congr
  intro i u hu
  rw [homotopy_mon, hu.content_eq, add_assoc]

theorem pivot_le {α : ι →₀ ℕ} (h : α.support.Nonempty) {w : List ι}
    (hw : content w ≤ α) {i : ι} (hi : i ∈ w) : α.support.min' h ≤ i := by
  apply Finset.min'_le
  exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (((content_pos_iff w i).mpr hi).trans_le (hw i)))

theorem pivot_pos {α : ι →₀ ℕ} (h : α.support.Nonempty) : 0 < α (α.support.min' h) :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))

theorem boundary_homotopy_mon (b : ι →₀ ℕ) (w : List ι) :
    polyBoundary K ι (homotopy K ι (mon K b w)) =
      pack K (b+content w) (boundary (fun _ : ι => (1 : K)) (coneAt K (b+content w) (face K w))) := by
  let α := b+content w
  have hw : content w ≤ α := fun j ↦ Nat.le_add_left _ _
  rw [homotopy_mon]
  change polyBoundary K ι (pack K α (coneAt K α (face K w))) = _
  by_cases h : α.support.Nonempty
  · let a := α.support.min' h
    change polyBoundary K ι (pack K α (coneAt K α (face K w))) =
      pack K α (boundary _ (coneAt K α (face K w)))
    rw [coneAt, dif_pos h, simplexCone_face]
    by_cases ha : a ∈ w
    · rw [if_pos ha]; simp
    · rw [if_neg ha]; exact boundary_pack K α _ (content_cons_le hw ha (pivot_pos h))
  · change polyBoundary K ι (pack K α (coneAt K α (face K w))) =
      pack K α (boundary _ (coneAt K α (face K w)))
    simp [coneAt, h]

/-- K-linear completion of evaluation at zero in the empty-word coordinate. -/
def augK (ι : Type*) : Words (Poly K ι) ι →ₗ[K] K :=
  (MvPolynomial.aeval (fun _ : ι ↦ (0 : K))).toLinearMap.comp (Finsupp.lapply [])

def unitK (ι : Type*) : K →ₗ[K] Words (Poly K ι) ι :=
  LinearMap.id.smulRight (mon K 0 [])

theorem augK_apply (z : Words (Poly K ι) ι) :
    augK K ι z = MvPolynomial.eval (fun _ ↦ (0 : K)) (z []) := rfl

theorem augK_mon (b : ι →₀ ℕ) (w : List ι) :
    augK K ι (mon K b w) = if w = [] ∧ b = 0 then 1 else 0 := by
  classical
  rw [augK_apply, MvPolynomial.eval_zero']
  by_cases hw : w = []
  · subst w; simp [mon, MvPolynomial.constantCoeff_monomial]
  · simp [mon, Finsupp.single_apply, hw, Ne.symm hw]

theorem homotopy_identity_mon (b : ι →₀ ℕ) (w : List ι) (hs : w.Pairwise (· < ·)) :
    polyBoundary K ι (homotopy K ι (mon K b w)) +
      homotopy K ι (polyBoundary K ι (mon K b w)) +
      unitK K ι (augK K ι (mon K b w)) = mon K b w := by
  let α := b+content w
  have hw : content w ≤ α := fun j ↦ Nat.le_add_left _ _
  rw [boundary_homotopy_mon, homotopy_boundary_mon, ← map_add, augK_mon]
  by_cases h : α.support.Nonempty
  · have hn : ¬ (w = [] ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩
      simpa [α, content] using h
    rw [if_neg hn, map_zero, add_zero]
    change pack K α (boundary _ (coneAt K α (face K w)) + coneAt K α (boundary _ (face K w))) = _
    rw [coneAt, dif_pos h, simplex_homotopy _ w hs (fun _ hi ↦ pivot_le h hw hi)]
    exact pack_total K b w
  · have hz : α = 0 := by simpa [Finsupp.support_nonempty_iff] using h
    have hb : b = 0 := by
      ext j
      have he := congrArg (fun d : ι →₀ ℕ => d j) hz
      change b j + content w j = 0 at he
      exact Nat.eq_zero_of_add_eq_zero_right he
    have hnil : w = [] := by
      cases w with
      | nil => rfl
      | cons i t =>
        have hp := (content_pos_iff (i::t) i).mpr (by simp)
        have := hw i
        rw [hz] at this
        simp at this
        omega
    subst b; subst w
    simp [content, coneAt, unitK]

theorem homotopy_mem {n : ℕ} {z : Words (Poly K ι) ι}
    (hz : z ∈ chains (Poly K ι) ι n) : homotopy K ι z ∈ chains (Poly K ι) ι (n+1) := by
  let T := (chains (Poly K ι) ι (n+1)).restrictScalars K
  apply monomial_induction K hz (fun v ↦ homotopy K ι v ∈ T) (by simp)
    (fun x y hx hy ↦ by simpa only [map_add] using T.add_mem hx hy)
    (fun c x hx ↦ by simpa only [map_smul] using T.smul_mem c hx)
  rintro b w ⟨hs,hlen⟩
  let α := b+content w
  have hw : content w ≤ α := fun j ↦ Nat.le_add_left _ _
  rw [homotopy_mon]
  change pack K α (coneAt K α (face K w)) ∈ T
  by_cases h : α.support.Nonempty
  · rw [coneAt, dif_pos h, simplexCone_face]
    split
    · simp
    · rename_i ha
      rw [pack_face]
      apply Finsupp.single_mem_supported
      refine ⟨List.pairwise_cons.mpr ⟨?_,hs⟩, by simp [hlen]⟩
      intro j hj
      exact lt_of_le_of_ne (pivot_le h hw hj) (fun he ↦ ha (he.symm ▸ hj))
  · simp [coneAt,h]

theorem homotopy_identity {n : ℕ} {z : Words (Poly K ι) ι}
    (hz : z ∈ chains (Poly K ι) ι n) :
    polyBoundary K ι (homotopy K ι z) + homotopy K ι (polyBoundary K ι z) +
      unitK K ι (augK K ι z) = z := by
  let d := (polyBoundary K ι).restrictScalars K
  let T := d.comp (homotopy K ι) + (homotopy K ι).comp d + (unitK K ι).comp (augK K ι)
  change T z = z
  apply monomial_induction K hz (fun v ↦ T v = v) (by simp) (fun u v hu hv ↦ by simp [hu,hv])
    (fun c u hu ↦ by simp [hu])
  exact fun b w hw ↦ homotopy_identity_mon K b w hw.1

end Bresinsky.Koszul
end
