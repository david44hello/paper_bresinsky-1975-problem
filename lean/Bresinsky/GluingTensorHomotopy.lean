/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GluingKoszulTerms
public import Bresinsky.KoszulVariableHomotopy

/-! # Null homotopy of the old monomial in the glued tensor complex -/

@[expose] public noncomputable section

namespace Bresinsky.GluingTensorHomotopy

open Koszul (RingOf)
open MonomialBasis (degrees generator)
open TensorMonomials (Term differential)
open GluingKoszulTerms (tensorIndex)
open scoped TensorProduct

universe u
variable {e : ℕ} {g : Fin e → ℕ} {d : ℕ}

/-- A factorization of the old monomial by the variable at the least vertex. -/
structure Factor (g : Fin e → ℕ) (d : ℕ) where
  vertex : Fin e
  least : ∀ i, vertex ≤ i
  rest : degrees g
  value : d = g vertex + rest.val

namespace Factor
variable (F : Factor g d) (K : Type u) [Field K]

include F in
theorem mem : d ∈ degrees g := by
  rw [F.value]
  exact (degrees g).add_mem (generator g F.vertex).property F.rest.property

def liftRest : RingOf K e :=
  Quotient.out (MonomialBasis.basis K g F.rest)

private theorem mk_liftRest : Ideal.Quotient.mk (RingHom.ker (TorRanks.semigroupMap K g))
    (F.liftRest K) = MonomialBasis.basis K g F.rest :=
  Ideal.Quotient.mk_out (MonomialBasis.basis K g F.rest)

def scalar : RingOf K e := F.liftRest K * MvPolynomial.X F.vertex

def multiply (n : ℕ) : Term K g n →ₗ[K] Term K g n :=
  (F.scalar K • (LinearMap.id : Term K g n →ₗ[RingOf K e] Term K g n)).restrictScalars K

theorem multiply_basis (n : ℕ) (s : degrees g) (w : Koszul.Face e n) :
    F.multiply K n (TensorMonomials.basis K g n (tensorIndex s w)) =
      TensorMonomials.basis K g n (tensorIndex (s + ⟨d, F.mem⟩) w) := by
  change F.scalar K • TensorMonomials.basis K g n (tensorIndex s w) = _
  unfold tensorIndex
  rw [TensorMonomials.basis_tmul, TensorMonomials.basis_tmul, TensorProduct.smul_tmul']
  congr 1
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, scalar, map_mul,
    mk_liftRest, MonomialBasis.mk_X_eq_basis, MonomialBasis.basis_mul_basis,
    MonomialBasis.basis_mul_basis]
  apply congrArg (MonomialBasis.basis K g)
  apply Subtype.ext
  change (F.rest.val + g F.vertex) + s.val = s.val + d
  have hv := F.value
  omega

def insertVertex (n : ℕ) : Koszul.Chain K e n →ₗ[RingOf K e] Koszul.Chain K e (n+1) :=
  ((Koszul.simplexCone (RingOf K e) F.vertex).comp (Koszul.chains _ _ n).subtype).codRestrict _
    fun z => by
      apply Koszul.supported_induction z.property
        (fun t => Koszul.simplexCone (RingOf K e) F.vertex t ∈ Koszul.chains _ _ (n+1))
      · simp
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      · intro w hw c
        rw [Koszul.single_eq_smul_face, map_smul]
        apply Submodule.smul_mem
        rw [Koszul.simplexCone_face]
        split_ifs with hv
        · exact Submodule.zero_mem _
        · apply Finsupp.single_mem_supported
          exact ⟨List.pairwise_cons.mpr ⟨fun i hi => lt_of_le_of_ne (F.least i)
            (fun eq => hv (eq.symm ▸ hi)), hw.1⟩, by simp [hw.2]⟩

private theorem insert_identity {n : ℕ} (z : Koszul.Chain K e n) :
    Koszul.boundary MvPolynomial.X (Koszul.simplexCone (RingOf K e) F.vertex z.val) +
      Koszul.simplexCone (RingOf K e) F.vertex (Koszul.boundary MvPolynomial.X z.val) =
        (MvPolynomial.X F.vertex : RingOf K e) • z.val := by
  apply Koszul.supported_induction z.property
    (fun v => Koszul.boundary MvPolynomial.X (Koszul.simplexCone _ F.vertex v) +
      Koszul.simplexCone _ F.vertex (Koszul.boundary MvPolynomial.X v) = (MvPolynomial.X F.vertex : RingOf K e) • v)
  · simp
  · intro x y hx hy
    simp only [map_add, smul_add]
    rw [add_add_add_comm, hx, hy]
  · intro w hw c
    rw [Koszul.single_eq_smul_face]
    simp only [map_smul, ← smul_add,
      Koszul.variable_homotopy_face MvPolynomial.X F.vertex w hw.1 (fun i _ => F.least i)]
    exact smul_comm c (MvPolynomial.X F.vertex : RingOf K e) _

private theorem boundary_zero (z : Koszul.Chain K e 0) :
    Koszul.boundary MvPolynomial.X z.val = 0 := by
  apply Koszul.supported_induction z.property (fun t => Koszul.boundary MvPolynomial.X t = 0)
    (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  intro w hw c
  obtain rfl : w = [] := List.length_eq_zero_iff.mp hw.2
  rw [Koszul.single_eq_smul_face, map_smul, Koszul.boundary_nil, smul_zero]

def scaled (n : ℕ) := F.liftRest K • F.insertVertex K n

private theorem scaled_zero (z : Koszul.Chain K e 0) :
    Koszul.differential K e 0 (F.scaled K 0 z) = F.scalar K • z := by
  have h := F.insert_identity K z
  rw [boundary_zero K z, map_zero, add_zero] at h
  apply Subtype.ext
  change Koszul.boundary _ (F.liftRest K • Koszul.simplexCone _ F.vertex z.val) = _
  rw [map_smul, h, smul_smul] <;> rfl

private theorem scaled_succ (n : ℕ) (z : Koszul.Chain K e (n+1)) :
    Koszul.differential K e (n+1) (F.scaled K (n+1) z) +
      F.scaled K n (Koszul.differential K e n z) = F.scalar K • z := by
  apply Subtype.ext
  change Koszul.boundary _ (F.liftRest K • Koszul.simplexCone _ F.vertex z.val) +
    F.liftRest K • Koszul.simplexCone _ F.vertex (Koszul.boundary _ z.val) = _
  rw [map_smul, ← smul_add, F.insert_identity K z, smul_smul] <;> rfl

def homotopy (n : ℕ) : Term K g n →ₗ[K] Term K g (n+1) :=
  ((F.scaled K n).lTensor (TorRanks.SemigroupAlgebra K g)).restrictScalars K

theorem homotopy_zero (x : Term K g 0) :
    differential K g 0 (F.homotopy K 0 x) = F.multiply K 0 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c z =>
    change c ⊗ₜ[RingOf K e] (Koszul.differential K e 0 (F.scaled K 0 z)) =
      F.scalar K • (c ⊗ₜ[RingOf K e] z)
    rw [scaled_zero, TensorProduct.tmul_smul]

theorem homotopy_succ (n : ℕ) (x : Term K g (n+1)) :
    differential K g (n+1) (F.homotopy K (n+1) x) +
      F.homotopy K n (differential K g n x) = F.multiply K (n+1) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  | tmul c z =>
    change c ⊗ₜ[RingOf K e] (Koszul.differential K e (n+1) (F.scaled K (n+1) z)) +
      c ⊗ₜ[RingOf K e] (F.scaled K n (Koszul.differential K e n z)) =
        F.scalar K • (c ⊗ₜ[RingOf K e] z)
    rw [← TensorProduct.tmul_add, scaled_succ, TensorProduct.tmul_smul]

end Factor
end Bresinsky.GluingTensorHomotopy
