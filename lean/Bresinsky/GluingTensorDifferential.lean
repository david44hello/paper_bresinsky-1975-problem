/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GluingTensorHomotopy
public import Bresinsky.GluingConeBlocks

/-! # The four inclusions and the differential on actual Koszul tensors -/

@[expose] public noncomputable section

set_option maxRecDepth 8192

namespace Bresinsky.GluingTensorDifferential

open MonomialBasis (degrees generator)
open TensorMonomials (Term differential expand)
open GluingKoszulTerms
open GluingTensorHomotopy (Factor)
open DivisorGluing (generators)

universe u
variable (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ) (d : ℕ)

abbrev vec {r : ℕ} (f : Fin r → ℕ) {n : ℕ} (s : degrees f) (w : Koszul.Face r n) :=
  TensorMonomials.basis K f n (tensorIndex s w)

private theorem expand_inj {r : ℕ} (f : Fin r → ℕ) (n : ℕ) :
    Function.Injective (expand K f n) :=
  Subtype.val_injective.comp (TensorMonomials.coordinates K f n).injective

abbrev liftWord (w : List (Fin e)) := w.map Fin.succ
abbrev withHead (w : List (Fin e)) := (0 : Fin (e+1)) :: liftWord w

private def ambient (p : Bool) (f : List (Fin e) → List (Fin (e+1))) :
    WeightProjection.Chains K g →ₗ[K] WeightProjection.Chains K (generators g d) :=
  Finsupp.lmapDomain K K (fun b => (exponent g d p b.1, f b.2))

@[simp] private theorem ambient_basis (p : Bool) (f : List (Fin e) → List (Fin (e+1)))
    (s : degrees g) (w : List (Fin e)) :
    ambient K g d p f (WeightProjection.basisWord K g (s,w)) =
      WeightProjection.basisWord K _ (exponent g d p s, f w) := by
  simp [ambient, WeightProjection.basisWord]

def embed {n k : ℕ} (p : Bool) (f : Koszul.Face e n → Koszul.Face (e+1) k) :
    Term K g n →ₗ[K] Term K (generators g d) k :=
  (TensorMonomials.basis K g n).constr K fun b =>
    vec K _ (exponent g d p b.val.1) (f ⟨b.val.2, b.property⟩)

def old (p : Bool) (n : ℕ) := embed K g d p (@liftFace e n)
def pref (p : Bool) (n : ℕ) := embed K g d p (@prefixFace e n)

@[simp] theorem old_vec (p : Bool) {n : ℕ} (s : degrees g) (w : Koszul.Face e n) :
    old K g d p n (vec K g s w) = vec K _ (exponent g d p s) (liftFace w) :=
  (TensorMonomials.basis K g n).constr_basis K _ _

@[simp] theorem pref_vec (p : Bool) {n : ℕ} (s : degrees g) (w : Koszul.Face e n) :
    pref K g d p n (vec K g s w) = vec K _ (exponent g d p s) (prefixFace w) :=
  (TensorMonomials.basis K g n).constr_basis K _ _

private theorem expand_embed {n k : ℕ} (p : Bool) (f : Koszul.Face e n → Koszul.Face (e+1) k)
    (fn : List (Fin e) → List (Fin (e+1))) (hf : ∀ w, (f w).val = fn w.val) (x : Term K g n) :
    expand K _ k (embed K g d p f x) = ambient K g d p fn (expand K g n x) := by
  apply LinearMap.congr_fun (f := (expand K _ k).comp (embed K g d p f))
    (g := (ambient K g d p fn).comp (expand K g n))
  apply (TensorMonomials.basis K g n).ext
  rintro ⟨⟨s, w⟩, hw⟩
  simp [embed, vec, hf]

private theorem expand_old (p : Bool) (n : ℕ) (x : Term K g n) :
    expand K _ n (old K g d p n x) = ambient K g d p liftWord (expand K g n x) :=
  expand_embed K g d p liftFace liftWord (fun _ => rfl) x

private theorem expand_pref (p : Bool) (n : ℕ) (x : Term K g n) :
    expand K _ (n+1) (pref K g d p n x) = ambient K g d p withHead (expand K g n x) :=
  expand_embed K g d p prefixFace withHead (fun _ => rfl) x

private theorem ambient_d_vec (p : Bool) (fn : List (Fin e) → List (Fin (e+1))) (n : ℕ)
    (s : degrees g) (w : Koszul.Face e (n+1)) :
    ambient K g d p fn (expand K g n (differential K g n (vec K g s w))) =
      Koszul.alternate (fun i u => WeightProjection.basisWord K _
        (exponent g d p (s + generator g i), fn u)) w.val := by
  rw [show expand K g n (differential K g n (vec K g s w)) = _ from
    TensorMonomials.expand_differential_basis K g n s w, Koszul.map_alternate_linear]
  simp only [ambient_basis]

theorem d_old (p : Bool) (n : ℕ) (x : Term K g (n+1)) :
    differential K _ n (old K g d p (n+1) x) = old K g d p n (differential K g n x) := by
  apply LinearMap.congr_fun (f := (differential K _ n).comp (old K g d p (n+1)))
    (g := (old K g d p n).comp (differential K g n))
  apply (TensorMonomials.basis K g (n+1)).ext
  rintro ⟨⟨s, w⟩, hw⟩
  let v : Koszul.Face e (n+1) := ⟨w, hw⟩
  change differential K _ n (old K g d p _ (vec K g s v)) =
    old K g d p n (differential K g n (vec K g s v))
  apply expand_inj K (generators g d) n
  rw [old_vec, expand_old, ambient_d_vec]
  exact expand_differential_old g d K n p s v

variable {g d} (F : Factor g d)

def cross (p : Bool) (n : ℕ) : Term K g n →ₗ[K] Term K g n :=
  if p then F.multiply K n else LinearMap.id

@[simp] theorem cross_even (n : ℕ) : cross K F false n = LinearMap.id := rfl
@[simp] theorem cross_odd (n : ℕ) : cross K F true n = F.multiply K n := rfl

private theorem head_basis (p : Bool) {n : ℕ} (s : degrees g) (w : Koszul.Face e n) :
    expand K _ n (old K g d (!p) n (cross K F p n (vec K g s w))) =
      WeightProjection.basisWord K _
        (exponent g d p s + generator (generators g d) 0, liftWord w.val) := by
  cases p with
  | false =>
    rw [cross_even, LinearMap.id_apply, old_vec, even_add_new]
    exact TensorMonomials.expand_basis K _ n _
  | true =>
    rw [cross_odd, F.multiply_basis, old_vec, odd_add_new g d F.mem]
    exact TensorMonomials.expand_basis K _ n _

theorem d_pref_zero (p : Bool) (x : Term K g 0) :
    differential K _ 0 (pref K g d p 0 x) = old K g d (!p) 0 (cross K F p 0 x) := by
  apply LinearMap.congr_fun (f := (differential K _ 0).comp (pref K g d p 0))
    (g := (old K g d (!p) 0).comp (cross K F p 0))
  apply (TensorMonomials.basis K g 0).ext
  rintro ⟨⟨s, w⟩, hw⟩
  obtain rfl : w = [] := List.length_eq_zero_iff.mp hw.2
  let v : Koszul.Face e 0 := ⟨[], hw⟩
  change differential K _ 0 (pref K g d p 0 (vec K g s v)) =
    old K g d (!p) 0 (cross K F p 0 (vec K g s v))
  apply expand_inj K (generators g d) 0
  rw [pref_vec, expand_differential_prefix g d K 0 p s v, head_basis K F p s v]
  simp [v, Koszul.alternate, liftWord]

theorem d_pref_succ (p : Bool) (n : ℕ) (x : Term K g (n+1)) :
    differential K _ (n+1) (pref K g d p (n+1) x) =
      old K g d (!p) (n+1) (cross K F p (n+1) x) - pref K g d p n (differential K g n x) := by
  apply LinearMap.congr_fun (f := (differential K _ (n+1)).comp (pref K g d p (n+1)))
    (g := (old K g d (!p) (n+1)).comp (cross K F p (n+1)) -
      (pref K g d p n).comp (differential K g n))
  apply (TensorMonomials.basis K g (n+1)).ext
  rintro ⟨⟨s, w⟩, hw⟩
  let v : Koszul.Face e (n+1) := ⟨w, hw⟩
  change differential K _ (n+1) (pref K g d p _ (vec K g s v)) =
    old K g d (!p) _ (cross K F p _ (vec K g s v)) - pref K g d p n (differential K g n (vec K g s v))
  apply expand_inj K (generators g d) (n+1)
  rw [pref_vec, map_sub, head_basis, expand_pref, ambient_d_vec]
  exact expand_differential_prefix g d K (n+1) p s v

end Bresinsky.GluingTensorDifferential
