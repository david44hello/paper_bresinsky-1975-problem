/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GluingTensorDifferential
import Mathlib.Tactic.Abel

/-! # Block coordinates on the glued tensor differential

In positive degrees the first pair is the even, unprefixed copy and the
odd, prefixed copy. The second pair is the odd, unprefixed copy and the
even, prefixed copy. The shear removes multiplication from the first pair.
-/

@[expose] public noncomputable section

set_option maxRecDepth 8192

namespace Bresinsky.GluingTensorBlocks

open DivisorGluing (generators)
open TensorMonomials (Term differential)
open GluingKoszulTerms
open GluingTensorDifferential
open GluingTensorHomotopy (Factor)
open GluingConeBlocks (step shear)

universe u
variable (K : Type u) [Field K] {e : ℕ} {g : Fin e → ℕ} {d : ℕ}

abbrev Pair (g : Fin e → ℕ) (n : ℕ) := Term K g (n+1) × Term K g n
abbrev Blocks (g : Fin e → ℕ) (n : ℕ) := Pair K g n × Pair K g n

abbrev Idx (g : Fin e → ℕ) (n : ℕ) := ↥(TensorMonomials.indices g n)

def blockIndex (g : Fin e → ℕ) (n : ℕ) :
    ((Idx g (n+1) ⊕ Idx g n) ⊕ (Idx g (n+1) ⊕ Idx g n)) ≃ SplitIndex g (n+1) where
  toFun
    | .inl (.inl b) => ((false, b.val.1), .inl ⟨b.val.2,b.property⟩)
    | .inl (.inr b) => ((true, b.val.1), .inr ⟨b.val.2,b.property⟩)
    | .inr (.inl b) => ((true, b.val.1), .inl ⟨b.val.2,b.property⟩)
    | .inr (.inr b) => ((false, b.val.1), .inr ⟨b.val.2,b.property⟩)
  invFun
    | ((false,s), .inl w) => .inl (.inl (tensorIndex s w))
    | ((true,s), .inr w) => .inl (.inr (tensorIndex s w))
    | ((true,s), .inl w) => .inr (.inl (tensorIndex s w))
    | ((false,s), .inr w) => .inr (.inr (tensorIndex s w))
  left_inv := by rintro ((b|b)|(b|b)) <;> rfl
  right_inv := by rintro ⟨⟨p,s⟩,w⟩; cases p <;> cases w <;> rfl

variable (F : Factor g d) (ho : Odd d)

def raw (n : ℕ) : Blocks K g n ≃ₗ[K] Term K (generators g d) (n+1) :=
  let B := (TensorMonomials.basis K g (n+1)).prod (TensorMonomials.basis K g n)
  (B.prod B).equiv (TensorMonomials.basis K _ (n+1))
    ((blockIndex g n).trans (indexEquiv g d F.mem ho (n+1)))

def rawZero : (Term K g 0 × Term K g 0) ≃ₗ[K] Term K (generators g d) 0 :=
  let B := TensorMonomials.basis K g 0
  (B.prod B).equiv (TensorMonomials.basis K _ 0)
    ((copyIndexEquiv g 0).symm.trans (indexEquiv g d F.mem ho 0))

private theorem raw_apply (n : ℕ) (a : Blocks K g n) :
    raw K F ho n a = (old K g d false _ a.1.1 + pref K g d true _ a.1.2) +
      (old K g d true _ a.2.1 + pref K g d false _ a.2.2) := by
  let B := (TensorMonomials.basis K g (n+1)).prod (TensorMonomials.basis K g n)
  let M := ((old K g d false (n+1)).coprod (pref K g d true n)).coprod
    ((old K g d true (n+1)).coprod (pref K g d false n))
  change raw K F ho n a = M a
  apply LinearMap.congr_fun (f := (raw K F ho n).toLinearMap) (g := M)
  apply (B.prod B).ext
  rintro ((b|b)|(b|b))
  all_goals
    change (B.prod B).equiv _ _ ((B.prod B) _) = _
    rw [Module.Basis.equiv_apply]
    rcases b with ⟨⟨s,w⟩,hw⟩
    simp only [B, M, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.coprod_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, add_zero]
    first
    | exact (old_vec K g d false s ⟨w,hw⟩).symm
    | exact (old_vec K g d true s ⟨w,hw⟩).symm
    | exact (pref_vec K g d false s ⟨w,hw⟩).symm
    | exact (pref_vec K g d true s ⟨w,hw⟩).symm

private theorem rawZero_apply (a : Term K g 0 × Term K g 0) :
    rawZero K F ho a = old K g d false 0 a.1 + old K g d true 0 a.2 := by
  let B := TensorMonomials.basis K g 0
  let M := (old K g d false 0).coprod (old K g d true 0)
  change rawZero K F ho a = M a
  apply LinearMap.congr_fun (f := (rawZero K F ho).toLinearMap) (g := M)
  apply (B.prod B).ext
  rintro (b|b)
  all_goals
    change (B.prod B).equiv _ _ ((B.prod B) _) = _
    rw [Module.Basis.equiv_apply]
    rcases b with ⟨⟨s,w⟩,hw⟩
    simp only [B, M, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.coprod_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, add_zero]
    first
    | exact (old_vec K g d false s ⟨w,hw⟩).symm
    | exact (old_vec K g d true s ⟨w,hw⟩).symm

private theorem raw_d (n : ℕ) (z : Blocks K g (n+1)) :
    differential K _ (n+1) (raw K F ho (n+1) z) = raw K F ho n
      (step (differential K g (n+1)) (differential K g n) (F.multiply K (n+1)) z.1,
       step (differential K g (n+1)) (differential K g n) LinearMap.id z.2) := by
  simp only [raw_apply, map_add, GluingConeBlocks.step_apply, map_neg,
    d_old, d_pref_succ K F, cross_even, cross_odd, Bool.not_true, Bool.not_false, LinearMap.id_apply]
  abel

private theorem raw_d_zero (z : Blocks K g 0) :
    differential K _ 0 (raw K F ho 0 z) = rawZero K F ho
      (differential K g 0 z.1.1 + F.multiply K 0 z.1.2,
       differential K g 0 z.2.1 + z.2.2) := by
  simp only [raw_apply, rawZero_apply, map_add, d_old, d_pref_zero K F,
    cross_even, cross_odd, Bool.not_true, Bool.not_false, LinearMap.id_apply]

def assembleZero := rawZero K F ho

def assemble (n : ℕ) : Blocks K g n ≃ₗ[K] Term K (generators g d) (n+1) :=
  (((shear (F.homotopy K n)).symm).prodCongr (LinearEquiv.refl K (Pair K g n))).trans (raw K F ho n)

private theorem assemble_apply (n : ℕ) (z : Blocks K g n) :
    assemble K F ho n z = raw K F ho n ((shear (F.homotopy K n)).symm z.1,z.2) := rfl

/-- The degree-one boundary has no targets for the prefixed coordinates. -/
theorem assemble_d_zero (z : Blocks K g 0) :
    differential K _ 0 (assemble K F ho 0 z) = assembleZero K F ho
      (differential K g 0 z.1.1, differential K g 0 z.2.1 + z.2.2) := by
  change differential K _ 0 (raw K F ho 0 ((z.1.1 - F.homotopy K 0 z.1.2, z.1.2),z.2)) = _
  rw [raw_d_zero]
  apply congrArg (rawZero K F ho)
  apply Prod.ext
  · change differential K g 0 (z.1.1 - F.homotopy K 0 z.1.2) + F.multiply K 0 z.1.2 = _
    rw [map_sub, F.homotopy_zero, sub_add_cancel]
  · rfl

set_option maxHeartbeats 2000000 in
/-- After the shear, only the identity block has an off-diagonal entry. -/
theorem assemble_d (n : ℕ) (z : Blocks K g (n+1)) :
    differential K _ (n+1) (assemble K F ho (n+1) z) = assemble K F ho n
      ((differential K g (n+1) z.1.1, -differential K g n z.1.2),
       (differential K g (n+1) z.2.1 + z.2.2, -differential K g n z.2.2)) := by
  let S := shear (F.homotopy K (n+1))
  let T := shear (F.homotopy K n)
  let D := differential K g (n+1)
  let D' := differential K g n
  let q : Pair K g n := (D z.1.1, -D' z.1.2)
  simp only [assemble_apply]
  have h : step D D' (F.multiply K (n+1)) (S.symm z.1) = T.symm q := by
    apply T.injective
    rw [T.apply_symm_apply]
    calc
      _ = step D D' 0 (S (S.symm z.1)) :=
        GluingConeBlocks.shear_step D D' _ _ _ (F.homotopy_succ K n) _
      _ = q := by rw [S.apply_symm_apply]; exact Prod.ext (add_zero _) rfl
  exact (raw_d K F ho n (S.symm z.1, z.2)).trans
    (congrArg (fun w : Pair K g n => raw K F ho n (w, step D D' LinearMap.id z.2)) h)

end Bresinsky.GluingTensorBlocks
