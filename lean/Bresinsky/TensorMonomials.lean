/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.GradedTorBasics
public import Bresinsky.KoszulResolution
public import Bresinsky.WeightProjection
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Semigroup monomial coordinates on the tensor of the Koszul resolution -/

@[expose] public noncomputable section

namespace Bresinsky.TensorMonomials

open TorRanks
open scoped TensorProduct

universe u

variable {e : ℕ}

/-- The allowed indices in homological degree `n` of the expanded complex. -/
abbrev indices (g : Fin e → ℕ) (n : ℕ) : Set (WeightProjection.Index g) :=
  {b | b.2 ∈ Koszul.faceSet (Fin e) n}

variable (K : Type u) [Field K] (g : Fin e → ℕ)

abbrev Term (n : ℕ) := SemigroupAlgebra K g ⊗[Koszul.RingOf K e] Koszul.Chain K e n

abbrev supported (n : ℕ) : Submodule K (WeightProjection.Chains K g) :=
  Finsupp.supported K K (indices g n)

/-- Identify a face and its coefficient exponent with the corresponding expanded index. -/
def indexEquiv (n : ℕ) :
    (Σ _ : Koszul.Face e n, MonomialBasis.degrees g) ≃ ↥(indices g n) where
  toFun p := ⟨(p.2, p.1.val), p.1.property⟩
  invFun p := ⟨⟨p.val.2, p.property⟩, p.val.1⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Expand a tensor in the Koszul word basis with coefficients in the semigroup algebra. -/
def wordCoordinates (n : ℕ) :
    Term K g n ≃ₗ[K] Koszul.Face e n →₀ SemigroupAlgebra K g := by
  classical
  exact (TensorProduct.equivFinsuppOfBasisRight (M := SemigroupAlgebra K g)
    (Koszul.chainBasis K e n)).restrictScalars K

/-- The `K`-basis of the tensor term indexed by semigroup exponents and legal words. -/
def basis (n : ℕ) : Module.Basis (indices g n) K (Term K g n) :=
  ((Finsupp.basis (fun _ : Koszul.Face e n => MonomialBasis.basis K g)).map
    (wordCoordinates K g n).symm).reindex (indexEquiv g n)

theorem basis_tmul (n : ℕ) (s : MonomialBasis.degrees g) (w : Koszul.Face e n) :
    basis K g n ⟨(s, w.val), w.property⟩ =
      MonomialBasis.basis K g s ⊗ₜ[Koszul.RingOf K e] Koszul.chainBasis K e n w := by
  classical
  rw [basis, Module.Basis.reindex_apply, Module.Basis.map_apply, Finsupp.coe_basis]
  change (TensorProduct.equivFinsuppOfBasisRight (M := SemigroupAlgebra K g)
    (Koszul.chainBasis K e n)).symm (Finsupp.single w (MonomialBasis.basis K g s)) = _
  simp [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_single_index]

/-- All and only the coordinates on increasing length-`n` words occur. -/
def coordinates (n : ℕ) : Term K g n ≃ₗ[K] supported K g n :=
  (basis K g n).repr.trans (Finsupp.supportedEquivFinsupp (R := K) (indices g n)).symm

/-- Include the tensor term in the ambient coordinates used by the weight projections. -/
def expand (n : ℕ) : Term K g n →ₗ[K] WeightProjection.Chains K g :=
  (supported K g n).subtype.comp (coordinates K g n).toLinearMap

@[simp] theorem expand_basis (n : ℕ) (b : indices g n) :
    expand K g n (basis K g n b) = WeightProjection.basisWord K g b.val := by
  change ((Finsupp.supportedEquivFinsupp (R := K) (indices g n)).symm
    ((basis K g n).repr (basis K g n b)) : WeightProjection.Chains K g) = _
  rw [Module.Basis.repr_self]
  exact Finsupp.supportedEquivFinsupp_symm_single (indices g n) b 1

@[simp] theorem expand_tmul (n : ℕ) (s : MonomialBasis.degrees g) (w : Koszul.Face e n) :
    expand K g n (MonomialBasis.basis K g s ⊗ₜ[Koszul.RingOf K e] Koszul.chainBasis K e n w) =
      WeightProjection.basisWord K g (s, w.val) := by
  rw [← basis_tmul, expand_basis]

/-- The tensor of the actual polynomial differential, restricted to coefficient scalars. -/
def differential (n : ℕ) : Term K g (n+1) →ₗ[K] Term K g n :=
  ((Koszul.differential K e n).lTensor (SemigroupAlgebra K g)).restrictScalars K

private def wordOrZero (e n : ℕ) (v : List (Fin e)) : Koszul.Chain K e n := by
  classical
  exact if hv : v ∈ Koszul.faceSet (Fin e) n then Koszul.chainBasis K e n ⟨v, hv⟩ else 0

private theorem deleted_mem {n : ℕ} (w : Koszul.Face e (n+1)) {i : Fin e} {v : List (Fin e)}
    (hv : Koszul.Delete i w.val v) : v ∈ Koszul.faceSet (Fin e) n :=
  ⟨w.property.1.sublist hv.sublist, Nat.add_right_cancel (hv.length_eq.trans w.property.2)⟩

private theorem differential_word (n : ℕ) (w : Koszul.Face e (n+1)) :
    Koszul.differential K e n (Koszul.chainBasis K e (n+1) w) =
      Koszul.alternate (fun i v => (MvPolynomial.X i : Koszul.RingOf K e) • wordOrZero K e n v)
        w.val := by
  classical
  apply Subtype.ext
  let incl : Koszul.Chain K e n →+ Koszul.Words (Koszul.RingOf K e) (Fin e) :=
    (Koszul.chains (Koszul.RingOf K e) (Fin e) n).subtype.toAddMonoidHom
  let f : Fin e → List (Fin e) → Koszul.Chain K e n :=
    fun i v => (MvPolynomial.X i : Koszul.RingOf K e) • wordOrZero K e n v
  change (Koszul.differential K e n (Koszul.chainBasis K e (n+1) w)).val =
    incl (Koszul.alternate f w.val)
  rw [Koszul.differential_basis]
  refine Eq.trans ?_ (Koszul.map_alternate incl w.val f).symm
  apply Koszul.alternate_congr
  intro i v hv
  change _ = (MvPolynomial.X i : Koszul.RingOf K e) • (wordOrZero K e n v).val
  rw [wordOrZero, dif_pos (deleted_mem w hv), Koszul.chainBasis_val]

/-- Signed deletion of vertex `i` adds `g i` to the residual monomial exponent. -/
theorem expand_differential_basis (n : ℕ) (s : MonomialBasis.degrees g)
    (w : Koszul.Face e (n+1)) :
    expand K g n (differential K g n (basis K g (n+1) ⟨(s, w.val), w.property⟩)) =
      Koszul.alternate (fun i v =>
        WeightProjection.basisWord K g (s + MonomialBasis.generator g i, v)) w.val := by
  classical
  rw [basis_tmul]
  change expand K g n (MonomialBasis.basis K g s ⊗ₜ[Koszul.RingOf K e]
    Koszul.differential K e n (Koszul.chainBasis K e (n+1) w)) = _
  rw [differential_word]
  let T : Koszul.Chain K e n →+ WeightProjection.Chains K g :=
    (expand K g n).toAddMonoidHom.comp
      ((TensorProduct.mk (Koszul.RingOf K e) (SemigroupAlgebra K g) (Koszul.Chain K e n)
        (MonomialBasis.basis K g s)).toAddMonoidHom)
  let f : Fin e → List (Fin e) → Koszul.Chain K e n :=
    fun i v => (MvPolynomial.X i : Koszul.RingOf K e) • wordOrZero K e n v
  change T (Koszul.alternate f w.val) = _
  refine (Koszul.map_alternate T w.val f).trans ?_
  apply Koszul.alternate_congr
  intro i v hv
  change expand K g n (MonomialBasis.basis K g s ⊗ₜ[Koszul.RingOf K e]
    ((MvPolynomial.X i : Koszul.RingOf K e) • wordOrZero K e n v)) = _
  rw [wordOrZero, dif_pos (deleted_mem w hv), ← TensorProduct.smul_tmul,
    MonomialBasis.X_smul_basis, expand_tmul]

set_option maxRecDepth 8192 in
/-- Expansion intertwines the Koszul tensor differential with the shared ambient boundary. -/
theorem expand_differential (n : ℕ) :
    (expand K g n).comp (differential K g n) =
      (WeightProjection.boundary K g).comp (expand K g (n+1)) := by
  apply (basis K g (n+1)).ext
  rintro ⟨⟨s, v⟩, hv⟩
  have hword : WeightProjection.boundary K g (WeightProjection.basisWord K g (s, v)) =
      Koszul.alternate (fun i u =>
        WeightProjection.basisWord K g (s + MonomialBasis.generator g i, u)) v := by
    simp [WeightProjection.boundary, WeightProjection.basisWord]
  simp only [LinearMap.comp_apply, expand_basis, hword]
  exact expand_differential_basis K g n s ⟨v, hv⟩

/-- Coordinates with the precise restricted scalar action used in the Tor comparison. -/
def resolutionCoordinates (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap K (Koszul.RingOf K e))).obj
      ((GradedTorBasics.tensorResolutionComplex K g (Koszul.resolution K e)).X n) ≃ₗ[K]
        supported K g n where
  __ := (coordinates K g n).toAddEquiv
  map_smul' a x := by
    let z : Term K g n := x
    change coordinates K g n (algebraMap K (Koszul.RingOf K e) a • z) = a • coordinates K g n z
    rw [IsScalarTower.algebraMap_smul (Koszul.RingOf K e), map_smul]

theorem coe_resolutionCoordinates (n : ℕ) (z : Term K g n) :
    (resolutionCoordinates K g n z : WeightProjection.Chains K g) = expand K g n z := rfl

/-- The same commuting equation at the differential used in the actual Tor comparison. -/
theorem expand_resolution_d (n : ℕ) (z : Term K g (n+1)) :
    expand K g n ((GradedTorBasics.tensorResolutionComplex K g (Koszul.resolution K e)).d
      (n+1) n z) = WeightProjection.boundary K g (expand K g (n+1) z) := by
  change expand K g n ((((Koszul.complex K e).d (n+1) n).hom.lTensor (SemigroupAlgebra K g)) z) = _
  rw [Koszul.complex_d]
  exact LinearMap.congr_fun (expand_differential K g n) z

end Bresinsky.TensorMonomials
