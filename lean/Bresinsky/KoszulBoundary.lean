/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! # The ordered Koszul differential

The carrier is temporarily the free module on *all* words. Its degree-n
submodule is supported on strictly increasing words with n letters. Such
words list the n-element subsets in increasing order. Applying the boundary
deletes each letter, with its variable as coefficient and alternating sign.
-/

@[expose] public section
noncomputable section
namespace Bresinsky.Koszul

variable {ι : Type*}

/-- `Delete i w u` records the occurrence of i removed from w to obtain u. -/
inductive Delete (i : ι) : List ι → List ι → Prop
  | head (u) : Delete i (i :: u) u
  | tail (j) {w u} (h : Delete i w u) : Delete i (j :: w) (j :: u)

theorem Delete.sublist {i : ι} {w u} (h : Delete i w u) : u.Sublist w := by
  induction h with
  | head u => exact (List.Sublist.refl u).cons _
  | tail j _ ih => exact ih.cons_cons j

theorem Delete.length_eq {i : ι} {w u} (h : Delete i w u) : u.length + 1 = w.length := by
  induction h with
  | head u => rfl
  | tail j _ ih => simp [List.length_cons, ih]

/-- Signed sum over all individual deletions, starting with a positive sign. -/
def alternate {A : Type*} [AddCommGroup A] (f : ι → List ι → A) : List ι → A
  | [] => 0
  | i :: t => f i t - alternate (fun j u => f j (i :: u)) t

/-- The sign in front of the zero-based position p is (-1)^p. -/
theorem alternate_eq_sum (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    (w : List ι) (f : ι → List ι → A) :
    alternate f w = ∑ p : Fin w.length, ((-1 : R)^p.val) • f (w.get p) (w.eraseIdx p.val) := by
  induction w generalizing f with
  | nil => simp [alternate]
  | cons i w ih =>
    rw [alternate, ih]
    change _ = ∑ p : Fin (w.length+1), ((-1 : R)^p.val) • f ((i::w).get p) ((i::w).eraseIdx p.val)
    rw [Fin.sum_univ_succ]
    simp [Fin.val_succ, pow_succ, mul_smul, sub_eq_add_neg]

theorem alternate_congr {A : Type*} [AddCommGroup A] {w : List ι} {f g : ι → List ι → A}
    (h : ∀ i u, Delete i w u → f i u = g i u) : alternate f w = alternate g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    simp only [alternate]
    exact congrArg₂ (· - ·) (h i w (.head w)) (ih fun j u hu ↦ h j (i::u) (.tail i hu))

theorem map_alternate {A B : Type*} [AddCommGroup A] [AddCommGroup B] (T : A →+ B)
    (w : List ι) (f : ι → List ι → A) :
    T (alternate f w) = alternate (fun j u => T (f j u)) w := by
  induction w generalizing f with
  | nil => exact T.map_zero
  | cons i w ih => simp only [alternate, map_sub, ih]

theorem smul_alternate {A B : Type*} [Ring A] [AddCommGroup B] [Module A B]
    (a : A) (w : List ι) (f : ι → List ι → B) :
    a • alternate f w = alternate (fun j u => a • f j u) w := by
  induction w generalizing f with
  | nil => exact smul_zero _
  | cons i w ih => simp only [alternate, smul_sub, ih]

theorem alternate_mem {A B : Type*} [Ring A] [AddCommGroup B] [Module A B]
    (S : Submodule A B) {w : List ι} {f : ι → List ι → B}
    (h : ∀ i u, Delete i w u → f i u ∈ S) : alternate f w ∈ S := by
  induction w generalizing f with
  | nil => exact S.zero_mem
  | cons i w ih =>
    exact S.sub_mem (h i w (.head w)) (ih fun j u hu ↦ h j (i::u) (.tail i hu))

abbrev Words (A ι : Type*) [Zero A] := List ι →₀ A
abbrev face (A : Type*) [Semiring A] (w : List ι) : Words A ι := Finsupp.single w 1

theorem single_eq_smul_face {A : Type*} [Semiring A] (a : A) (w : List ι) :
    Finsupp.single w a = a • face A w := by simp [face, Finsupp.smul_single]

noncomputable def «prefix» (A : Type*) [CommRing A] (i : ι) : Words A ι →ₗ[A] Words A ι :=
  Finsupp.linearCombination A fun u => face A (i::u)

@[simp] theorem prefix_face {A : Type*} [CommRing A] (i : ι) (u : List ι) :
    «prefix» A i (face A u) = face A (i::u) := by simp [«prefix», face]

noncomputable def boundary {A : Type*} [CommRing A] (x : ι → A) : Words A ι →ₗ[A] Words A ι :=
  Finsupp.linearCombination A fun w => alternate (fun i u => x i • face A u) w

theorem boundary_face {A : Type*} [CommRing A] (x : ι → A) (w : List ι) :
    boundary x (face A w) = alternate (fun i u => x i • face A u) w := by simp [boundary, face]

@[simp] theorem boundary_nil {A : Type*} [CommRing A] (x : ι → A) :
    boundary x (face A []) = 0 := by rw [boundary_face]; rfl

theorem boundary_cons {A : Type*} [CommRing A] (x : ι → A) (i : ι) (u : List ι) :
    boundary x (face A (i::u)) = x i • face A u - «prefix» A i (boundary x (face A u)) := by
  rw [boundary_face, alternate, boundary_face, ← LinearMap.toAddMonoidHom_coe («prefix» A i),
    map_alternate]
  simp only [LinearMap.toAddMonoidHom_coe, map_smul, prefix_face]

theorem boundary_prefix {A : Type*} [CommRing A] (x : ι → A) (i : ι) (z : Words A ι) :
    boundary x («prefix» A i z) = x i • z - «prefix» A i (boundary x z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, smul_add] <;> abel
  | single u a =>
    rw [single_eq_smul_face a u]
    simp only [map_smul, prefix_face, boundary_cons, smul_sub]
    rw [smul_comm a (x i)]

theorem boundary_squared {A : Type*} [CommRing A] (x : ι → A) (z : Words A ι) :
    boundary x (boundary x z) = 0 := by
  have onFace (u : List ι) : boundary x (boundary x (face A u)) = 0 := by
    induction u with
    | nil => simp
    | cons i u ih =>
      rw [boundary_cons, map_sub, map_smul, boundary_prefix, ih, map_zero, sub_zero, sub_self]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁,h₂]
  | single u a => rw [single_eq_smul_face a u]; simp only [map_smul, onFace, smul_zero]

/-- Finite-support induction confined to a specified set of words. -/
theorem supported_induction {A : Type*} [CommRing A] {s : Set (List ι)}
    {z : Words A ι} (hz : z ∈ Finsupp.supported A A s)
    (P : Words A ι → Prop) (h0 : P 0)
    (hadd : ∀ u v, P u → P v → P (u+v))
    (hsingle : ∀ w ∈ s, ∀ a : A, P (Finsupp.single w a)) : P z := by
  classical
  have aux (t : Finset (List ι)) (ht : ↑t ⊆ s) : P (∑ w ∈ t, Finsupp.single w (z w)) := by
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd _ _ (hsingle i (ht (Finset.mem_insert_self ..)) _)
        (ih fun w hw => ht (Finset.mem_insert_of_mem hw))
  have hsum : P (z.sum fun w c => Finsupp.single w c) := aux z.support hz
  simpa only [Finsupp.sum_single] using hsum

/-- The free module on the increasing words of exactly n vertices. -/
def faceSet (ι : Type*) [LinearOrder ι] (n : ℕ) : Set (List ι) :=
  {w | w.Pairwise (· < ·) ∧ w.length = n}

abbrev chains (A ι : Type*) [CommRing A] [LinearOrder ι] (n : ℕ) : Submodule A (Words A ι) :=
  Finsupp.supported A A (faceSet ι n)

theorem boundary_mem {A : Type*} [CommRing A] [LinearOrder ι] (x : ι → A) {n : ℕ}
    {z : Words A ι} (hz : z ∈ chains A ι (n+1)) : boundary x z ∈ chains A ι n := by
  apply supported_induction hz _ (by simp) (fun a b ha hb => by
    simpa only [map_add] using (chains A ι n).add_mem ha hb)
  rintro w ⟨hw,hlen⟩ a
  rw [single_eq_smul_face, map_smul, boundary_face]
  apply Submodule.smul_mem
  apply alternate_mem
  intro i u hu
  exact (chains A ι n).smul_mem _ (Finsupp.single_mem_supported A 1
    ⟨hw.sublist hu.sublist, by have := hu.length_eq; omega⟩)

end Bresinsky.Koszul
end
