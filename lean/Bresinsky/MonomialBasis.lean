/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.TorRanks
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-! # The monomial basis of the presented semigroup algebra -/

@[expose] public noncomputable section

namespace Bresinsky.MonomialBasis

open TorRanks

universe u

variable {e : ℕ}

/-- Exponents occurring in products of the generating monomials. -/
abbrev degrees (g : Fin e → ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range g)

/-- The exponent of the image of the variable with index `i`. -/
def generator (g : Fin e → ℕ) (i : Fin e) : degrees g :=
  ⟨g i, AddSubmonoid.subset_closure ⟨i, rfl⟩⟩

variable (K : Type u) [Field K] (g : Fin e → ℕ)

private theorem closure_powers :
    (Submonoid.closure (Set.range (fun i => (Polynomial.X : Polynomial K) ^ g i)) :
      Set (Polynomial K)) =
      Set.range (fun s : degrees g => (Polynomial.X : Polynomial K) ^ (s : ℕ)) := by
  ext p
  constructor
  · intro hp
    change p ∈ Submonoid.closure _ at hp
    induction hp using Submonoid.closure_induction with
    | mem p hp =>
      obtain ⟨i, rfl⟩ := hp
      exact ⟨generator g i, rfl⟩
    | one => exact ⟨0, pow_zero _⟩
    | mul p q _ _ hp hq =>
      obtain ⟨s, rfl⟩ := hp
      obtain ⟨t, rfl⟩ := hq
      exact ⟨s + t, pow_add _ _ _⟩
  · rintro ⟨⟨n, hn⟩, rfl⟩
    change (Polynomial.X : Polynomial K) ^ n ∈ Submonoid.closure _
    induction hn using AddSubmonoid.closure_induction with
    | mem n hn =>
      obtain ⟨i, rfl⟩ := hn
      exact Submonoid.subset_closure ⟨i, rfl⟩
    | zero => rw [pow_zero]; exact Submonoid.one_mem _
    | add s t _ _ hs ht => rw [pow_add]; exact Submonoid.mul_mem _ hs ht

/-- The image is spanned by one power of the polynomial variable for every generated exponent. -/
theorem range_eq_span :
    (semigroupMap K g).range.toSubmodule =
      Submodule.span K (Set.range (fun s : degrees g => (Polynomial.X : Polynomial K) ^ (s : ℕ))) := by
  rw [semigroupMap_range, Algebra.adjoin_eq_span, closure_powers]

/-- Distinct generated exponents select a subfamily of the polynomial monomial basis. -/
theorem powers_independent :
    LinearIndependent K (fun s : degrees g => (Polynomial.X : Polynomial K) ^ (s : ℕ)) := by
  simpa only [Function.comp_def, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow] using
    (Polynomial.basisMonomials K).linearIndependent.comp
      (fun s : degrees g => (s : ℕ)) Subtype.val_injective

/-- The polynomial image has one monomial basis vector for each generated exponent. -/
def imageBasis : Module.Basis (degrees g) K (semigroupMap K g).range :=
  (Module.Basis.span (powers_independent K g)).map
    ((LinearEquiv.ofEq _ _ (range_eq_span K g).symm).trans (semigroupMap K g).range.toSubmoduleEquiv)

/-- The monomial basis in the quotient ring used as the first argument of Tor. -/
def basis : Module.Basis (degrees g) K (SemigroupAlgebra K g) :=
  (imageBasis K g).map (semigroupAlgebraEquivRange K g).symm.toLinearEquiv

/-- Realize a quotient element as a polynomial in one variable. -/
def toPolynomial : SemigroupAlgebra K g →ₐ[K] Polynomial K :=
  (semigroupMap K g).range.val.comp (semigroupAlgebraEquivRange K g).toAlgHom

theorem toPolynomial_injective : Function.Injective (toPolynomial K g) :=
  Subtype.val_injective.comp (semigroupAlgebraEquivRange K g).injective

@[simp] theorem toPolynomial_mk (p : MvPolynomial (Fin e) K) :
    toPolynomial K g (Ideal.Quotient.mk (RingHom.ker (semigroupMap K g)) p) = semigroupMap K g p :=
  semigroupAlgebraEquivRange_mk K g p

@[simp] theorem toPolynomial_basis (s : degrees g) :
    toPolynomial K g (basis K g s) = (Polynomial.X : Polynomial K) ^ (s : ℕ) := by
  change ((semigroupAlgebraEquivRange K g
    ((semigroupAlgebraEquivRange K g).symm (imageBasis K g s))) : Polynomial K) = _
  rw [AlgEquiv.apply_symm_apply]
  exact Module.Basis.coe_span_apply (powers_independent K g) s

/-- Coordinates in the quotient basis are the ordinary coefficients at the corresponding degrees. -/
theorem repr_apply (x : SemigroupAlgebra K g) (s : degrees g) :
    (basis K g).repr x s = (toPolynomial K g x).coeff (s : ℕ) := by
  classical
  have h : (basis K g).coord s = (Polynomial.lcoeff K (s : ℕ)).comp (toPolynomial K g).toLinearMap := by
    apply (basis K g).ext
    intro t
    change (basis K g).repr (basis K g t) s = (toPolynomial K g (basis K g t)).coeff (s : ℕ)
    rw [Module.Basis.repr_self, toPolynomial_basis, Finsupp.single_apply, Polynomial.coeff_X_pow]
    by_cases he : t = s
    · subst t; simp
    · have hne : (s : ℕ) ≠ (t : ℕ) := fun hst => he (Subtype.ext hst.symm)
      simp only [if_neg he, if_neg hne]
  exact LinearMap.congr_fun h x

@[simp] theorem basis_mul_basis (s t : degrees g) :
    basis K g s * basis K g t = basis K g (s + t) := by
  apply toPolynomial_injective K g
  simp only [map_mul, toPolynomial_basis]
  exact (pow_add (Polynomial.X : Polynomial K) (s : ℕ) (t : ℕ)).symm

@[simp] theorem mk_X_eq_basis (i : Fin e) :
    Ideal.Quotient.mk (RingHom.ker (semigroupMap K g)) (MvPolynomial.X i) =
      basis K g (generator g i) := by
  apply toPolynomial_injective K g
  simp only [toPolynomial_mk, semigroupMap_X, toPolynomial_basis, generator]

/-- Multiplication by the class of a variable shifts the semigroup exponent. -/
theorem mk_X_mul_basis (i : Fin e) (s : degrees g) :
    Ideal.Quotient.mk (RingHom.ker (semigroupMap K g)) (MvPolynomial.X i) * basis K g s =
      basis K g (s + generator g i) := by
  rw [mk_X_eq_basis, basis_mul_basis, add_comm (generator g i) s]

/-- The same shift expressed using the presenting polynomial ring's module action. -/
theorem X_smul_basis (i : Fin e) (s : degrees g) :
    (MvPolynomial.X i : MvPolynomial (Fin e) K) • basis K g s = basis K g (s + generator g i) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  exact mk_X_mul_basis K g i s

end Bresinsky.MonomialBasis
