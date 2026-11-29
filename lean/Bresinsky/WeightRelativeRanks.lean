/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GeneralWeightSupport
public import Bresinsky.ExactSubcomplexRanks
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # A weight homology group from the two adjacent relative boundary ranks -/

public noncomputable section

namespace Bresinsky.WeightRelativeRanks

open CategoryTheory ActualWeightSpace GeneralWeightSupport

universe u
variable (K : Type u) [Field K]

private def embeddedHomology {V W X : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
    (S : ShortComplex (ModuleCat.{u} K)) (d : V →ₗ[K] W) (k : W →ₗ[K] X)
    (p : S.X₁ →ₗ[K] V) (m : S.X₂ →ₗ[K] W) (q : S.X₃ →ₗ[K] X)
    (hm : Function.Injective m) (hq : Function.Injective q)
    (upper : ∀ x, m (S.f x) = d (p x)) (lower : ∀ x, q (S.g x) = k (m x)) :
    S.homology ≃ₗ[K] CycleQuot K (m.range ⊓ k.ker) (p.range.map d) := by
  let Z := m.range ⊓ k.ker
  have mapZ : S.g.hom.ker.map m = Z := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x,rfl⟩, ?_⟩
      change k (m x) = 0
      rw [← lower, show S.g x = 0 from hx, map_zero]
    · rintro ⟨⟨x,rfl⟩, hx⟩
      refine ⟨x, hq ?_, rfl⟩
      rw [lower, map_zero]
      exact hx
  let E : S.g.hom.ker ≃ₗ[K] Z := (Submodule.equivMapOfInjective m hm _).trans
    (LinearEquiv.ofEq _ _ mapZ)
  have hB : S.moduleCatToCycles.range.map E.toLinearMap = (p.range.map d).submoduleOf Z := by
    ext z
    constructor
    · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
      change m (S.f x) ∈ p.range.map d
      exact ⟨p x, ⟨x,rfl⟩, (upper x).symm⟩
    · intro hz
      obtain ⟨_, ⟨x,rfl⟩, hx⟩ := (show z.val ∈ p.range.map d from hz)
      refine ⟨S.moduleCatToCycles x, ⟨x,rfl⟩, Subtype.ext ?_⟩
      exact (upper x).trans hx
  exact S.moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ E hB)

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

@[expose] def simplexObject (e n : ℕ) : ModuleCat.{u} K :=
  ModuleCat.of K ↥(Koszul.chains K (Fin e) n)

abbrev moduleQuot {V : Type u} [AddCommGroup V] [Module K V] (A : Submodule K V) := V ⧸ A

@[expose] def induced {V X : Type u} [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    (A : Submodule K V) (B : Submodule K X) (d : V →ₗ[K] X) (hd : A ≤ B.comap d) :
    moduleQuot K A →ₗ[K] moduleQuot K B := A.mapQ B d hd

variable {e : ℕ} (g : Fin e → ℕ) (h : ℕ)

abbrev present (n : ℕ) : Submodule K (simplexObject K e n) := (words g K n h).range

abbrev relativeTerm (n : ℕ) := moduleQuot K (V := simplexObject K e n) (present K g h n)

theorem differential_mem (n : ℕ) : present K g h (n+1) ≤
    (present K g h n).comap (simplexD K e n) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨(weightComplex K g h).d (n+1) n x, Subtype.ext (words_d g K n h x)⟩

set_option maxHeartbeats 1000000 in
abbrev quotientD (n : ℕ) : relativeTerm K g h (n+1) →ₗ[K] relativeTerm K g h n :=
  @induced K _ (simplexObject K e (n+1)) (simplexObject K e n)
    (simplexObject K e (n+1)).isAddCommGroup (simplexObject K e (n+1)).isModule
    (simplexObject K e n).isAddCommGroup (simplexObject K e n).isModule
    (present K g h (n+1)) (present K g h n) (simplexD K e n) (differential_mem K g h n)

private abbrev bundledLinear (A B : ModuleCat.{u} K) := A →ₗ[K] B

private def chainWords (n : ℕ) :
    bundledLinear K ((weightComplex K g h).X n) (simplexObject K e n) where
  toFun x := words g K n h x
  map_add' x y := (words g K n h).map_add x y
  map_smul' a x := (words g K n h).map_smul a x

set_option maxRecDepth 8192 in
def weightEquivSubcomplex (n : ℕ) :
    actualWeightSpace K g n h ≃ₗ[K] CycleQuot K (V := simplexObject K e n)
      (present K g h n ⊓ (simplexOutgoing K e n).ker)
      ((present K g h (n+1)).map (simplexD K e n)) := by
  let W := weightComplex K g h
  let S := W.sc' (n+1) n (n-1)
  have hn : (ComplexShape.down ℕ).next n = n-1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ i => exact ChainComplex.next_nat_succ i
  let E := W.homologyIsoSc' (n+1) n (n-1) (ChainComplex.prev ℕ n) hn
  refine (actualWeightSpaceEquiv K g n h).trans (E.toLinearEquiv.trans
    (@embeddedHomology K _ (simplexObject K e (n+1)) (simplexObject K e n) (simplexObject K e (n-1))
      (simplexObject K e (n+1)).isAddCommGroup (simplexObject K e (n+1)).isModule
      (simplexObject K e n).isAddCommGroup (simplexObject K e n).isModule
      (simplexObject K e (n-1)).isAddCommGroup (simplexObject K e (n-1)).isModule
      S (simplexD K e n) (simplexOutgoing K e n)
      (chainWords K g h (n+1)) (chainWords K g h n) (chainWords K g h (n-1))
      (words_injective g K n h) (words_injective g K (n-1) h) ?_ ?_))
  · exact fun x => Subtype.ext (words_d g K n h x)
  · intro x
    cases n with
    | zero =>
      change words g K 0 h (W.d 0 0 x) = 0
      rw [W.shape 0 0 (by decide)]
      exact map_zero _
    | succ i => exact Subtype.ext (words_d g K i h x)

theorem weight_rank_plus_quotient_ranks (he : 0 < e) (n : ℕ)
    [Module.Finite K (simplexObject K e (n+1))] :
    Module.finrank K (actualWeightSpace K g n h) +
      Module.finrank K (quotientD K g h (n+1)).range + Module.finrank K (quotientD K g h n).range =
      Module.finrank K (relativeTerm K g h (n+1)) := by
  rw [(weightEquivSubcomplex K g h n).finrank_eq]
  exact ExactSubcomplexRanks.finrank_subcomplex_homology_add (K := K)
    (U := simplexObject K e (n+2)) (V := simplexObject K e (n+1)) (W := simplexObject K e n)
    (X := simplexObject K e (n-1))
    (simplexD K e (n+1)) (simplexD K e n) (simplexOutgoing K e n)
    (present K g h (n+2)) (present K g h (n+1)) (present K g h n)
    (differential_mem K g h (n+1)) (differential_mem K g h n)
    (simplex_exact K he (n+1)) (simplex_exact K he n)

end Bresinsky.WeightRelativeRanks
