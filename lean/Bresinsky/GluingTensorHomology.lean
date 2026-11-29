/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GluingTensorBlocks
public import Bresinsky.GluingTensorCycles
public import Bresinsky.ZerothBetti
import Mathlib.Tactic.Abel

/-! # Actual Tor groups of an odd gluing -/

@[expose] public noncomputable section

set_option maxRecDepth 8192

namespace Bresinsky.GluingTensorHomology

open TensorMonomials (Term differential)
open DivisorGluing (generators)
open GluingTensorHomotopy (Factor)
open GluingTensorBlocks
open GluingTensorCycles
open TorRanks (actualTorSpace)

universe u
variable (K : Type u) [Field K] {e : ℕ} {g : Fin e → ℕ} {d : ℕ}
variable (F : Factor g d) (ho : Odd d)

private theorem cycle_parts (n : ℕ) (v : Blocks K g n)
    (h : differential K _ n (assemble K F ho n v) = 0) :
    differential K g n v.1.1 = 0 ∧ outgoing K g n v.1.2 = 0 ∧
      differential K g n v.2.1 + v.2.2 = 0 := by
  cases n with
  | zero =>
    rw [assemble_d_zero, map_eq_zero_iff _ (assembleZero K F ho).injective] at h
    exact ⟨congrArg Prod.fst h, rfl, congrArg Prod.snd h⟩
  | succ n =>
    rw [assemble_d, map_eq_zero_iff _ (assemble K F ho n).injective] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact ⟨congrArg Prod.fst h₁, neg_eq_zero.mp (congrArg Prod.snd h₁), congrArg Prod.fst h₂⟩

private theorem include_cycle (n : ℕ) (a : cycles K g (n+1)) (b : cycles K g n) :
    assemble K F ho n ((a.val,b.val),(0,0)) ∈ cycles K (generators g d) (n+1) := by
  change differential K _ n _ = 0
  cases n with
  | zero =>
    rw [assemble_d_zero]
    have ha : differential K g 0 a.val = 0 := a.property
    simp [ha]
  | succ n =>
    rw [assemble_d]
    have ha : differential K g (n+1) a.val = 0 := a.property
    have hb : differential K g n b.val = 0 := b.property
    simp [ha, hb]

def coord (n : ℕ) :
    cycles K (generators g d) (n+1) →ₗ[K] Blocks K g n :=
  (assemble K F ho n).symm.toLinearMap.comp (cycles K _ (n+1)).subtype

theorem coord_conditions (n : ℕ) (z : cycles K (generators g d) (n+1)) :
    differential K g n (coord K F ho n z).1.1 = 0 ∧ outgoing K g n (coord K F ho n z).1.2 = 0 ∧
      differential K g n (coord K F ho n z).2.1 + (coord K F ho n z).2.2 = 0 := by
  apply cycle_parts K F ho
  change differential K _ n (assemble K F ho n ((assemble K F ho n).symm z.val)) = 0
  rw [LinearEquiv.apply_symm_apply]
  exact z.property

def pairOfCycles (n : ℕ) :
    cycles K (generators g d) (n+1) →ₗ[K] cycles K g (n+1) × cycles K g n where
  toFun z :=
    let v := coord K F ho n z
    let h := coord_conditions K F ho n z
    (⟨v.1.1,h.1⟩, ⟨v.1.2,h.2.1⟩)
  map_add' x y := by apply Prod.ext <;> apply Subtype.ext <;> simp [map_add]
  map_smul' c x := by apply Prod.ext <;> apply Subtype.ext <;> simp [map_smul]

def project (n : ℕ) :
    cycles K (generators g d) (n+1) →ₗ[K] H K g (n+1) × H K g n :=
  ((cls K g (n+1)).prodMap (cls K g n)).comp (pairOfCycles K F ho n)

private def liftPair (n : ℕ) (a : cycles K g (n+1)) (b : cycles K g n) :
    cycles K (generators g d) (n+1) :=
  ⟨assemble K F ho n ((a.val,b.val),(0,0)), include_cycle K F ho n a b⟩

private theorem coord_liftPair (n : ℕ) (a : cycles K g (n+1)) (b : cycles K g n) :
    coord K F ho n (liftPair K F ho n a b) = ((a.val,b.val),(0,0)) :=
  (assemble K F ho n).symm_apply_apply ((a.val,b.val),(0,0))

private theorem pair_surj (n : ℕ) : Function.Surjective (pairOfCycles K F ho n) := by
  rintro ⟨a,b⟩
  refine ⟨liftPair K F ho n a b, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact congrArg (fun v : Blocks K g n => v.1.1) (coord_liftPair K F ho n a b)
  · exact congrArg (fun v : Blocks K g n => v.1.2) (coord_liftPair K F ho n a b)

theorem project_surj (n : ℕ) : Function.Surjective (project K F ho n) := by
  unfold project
  rw [LinearMap.coe_comp, LinearMap.coe_prodMap]
  exact ((cls_surj K g (n+1)).prodMap (cls_surj K g n)).comp (pair_surj K F ho n)

private theorem project_zero (n : ℕ) (z : cycles K (generators g d) (n+1)) :
    project K F ho n z = 0 ↔
      (∃ a, differential K g (n+1) a = (coord K F ho n z).1.1) ∧
      (∃ b, differential K g n b = (coord K F ho n z).1.2) := by
  change (cls K g (n+1) _, cls K g n _) = (0,0) ↔ _
  rw [Prod.ext_iff, cls_zero, cls_zero] <;> rfl

theorem kernel (n : ℕ) :
    (boundaries K (generators g d) (n+1)).submoduleOf (cycles K _ (n+1)) =
      (project K F ho n).ker := by
  ext z
  change (∃ y, differential K _ (n+1) y = z.val) ↔ project K F ho n z = 0
  rw [project_zero]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := (assemble K F ho (n+1)).surjective y
    rw [assemble_d] at hy
    have he := congrArg (assemble K F ho n).symm hy
    rw [LinearEquiv.symm_apply_apply] at he
    exact ⟨⟨v.1.1, congrArg (fun a : Blocks K g n => a.1.1) he⟩,
      ⟨-v.1.2, (map_neg _ _).trans (congrArg (fun a : Blocks K g n => a.1.2) he)⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let v := coord K F ho n z
    have ht : -differential K g n v.2.1 = v.2.2 := by
      have h := (coord_conditions K F ho n z).2.2
      change differential K g n v.2.1 + v.2.2 = 0 at h
      calc
        -differential K g n v.2.1 = -differential K g n v.2.1 +
          (differential K g n v.2.1 + v.2.2) := by rw [h, add_zero]
        _ = v.2.2 := by abel
    refine ⟨assemble K F ho (n+1) ((a,-b),(0,v.2.1)), ?_⟩
    rw [assemble_d]
    calc
      _ = assemble K F ho n v := by
        apply congrArg (assemble K F ho n)
        exact Prod.ext (Prod.ext ha (by simpa only [map_neg, neg_neg] using hb))
          (Prod.ext (by simp) ht)
      _ = z.val := (assemble K F ho n).apply_symm_apply _

/-- Two adjacent old homology groups give the new group at every positive
degree. An identity-block cycle has the explicit filling with coordinates (0,c). -/
def homologyEquiv (n : ℕ) : H K (generators g d) (n+1) ≃ₗ[K] (H K g (n+1) × H K g n) :=
  (Submodule.quotEquivOfEq _ _ (kernel K F ho n)).trans
    ((project K F ho n).quotKerEquivOfSurjective (project_surj K F ho n))

def actualTorSuccEquiv (n : ℕ) :
    actualTorSpace K (generators g d) (n+1) ≃ₗ[K] (actualTorSpace K g (n+1) × actualTorSpace K g n) :=
  (actualEquiv K _ (n+1)).trans ((homologyEquiv K F ho n).trans
    ((actualEquiv K g (n+1)).symm.prodCongr (actualEquiv K g n).symm))

/-- For a positive presentation both degree-zero complexes have exactly the constant class. -/
def actualTorZeroEquiv (hg : ∀ i, 0 < g i) (hd : 0 < d) :
    actualTorSpace K (generators g d) 0 ≃ₗ[K] actualTorSpace K g 0 := by
  have hnew : ∀ i, 0 < generators g d i := by
    intro i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i =>
      change 0 < 2 * g i
      exact Nat.mul_pos (by decide) (hg i)
  exact (ZerothBetti.actualTorZeroEquiv K _ hnew).trans (ZerothBetti.actualTorZeroEquiv K g hg).symm

end Bresinsky.GluingTensorHomology
