/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Type
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Congruence.Defs

@[expose] public section
namespace Bresinsky

def base (m : ℕ) : ℕ := m * (m + 1) * (2 * m + 3)
def layer (m : ℕ) : ℕ := 2 * (m + 1)^2
def gen (m : ℕ) : Fin 8 → ℕ :=
  ![base m, base m + m, base m + m + 1, base m + 2*m + 1,
    base m + layer m, base m + layer m + m, base m + layer m + m + 1,
    base m + layer m + 2*m + 1]
def H8 (m : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (Set.range (gen m))
def atoms (H : AddSubmonoid ℕ) : Set ℕ :=
  {x | x ∈ H ∧ x ≠ 0 ∧ ∀ y ∈ H, ∀ z ∈ H, x = y + z → y = 0 ∨ z = 0}
def cubeF (m : ℕ) : ℕ := 4*m^4 + 12*m^3 + 11*m^2 + m - 1

theorem cube_setGcd (m : ℕ) : Nat.setGcd (Set.range (gen m)) = 1 := by sorry
theorem cube_atoms {m : ℕ} (hm : 2 ≤ m) : atoms (H8 m) = Set.range (gen m) := by sorry
theorem H8_numerical_edim_eight {m : ℕ} (hm : 2 ≤ m) :
    {x : ℕ | x ∉ H8 m}.Finite ∧ (atoms (H8 m)).ncard = 8 := by sorry
theorem cubeF_not_mem {m : ℕ} (hm : 2 ≤ m) : cubeF m ∉ H8 m := by sorry
theorem H8_symmetric_frobenius_type {m : ℕ} (hm : 2 ≤ m) :
    SymmetricAt (H8 m) (cubeF m) ∧ IsGreatest {z : ℤ | ¬ IntMem (H8 m) z} (cubeF m : ℤ) ∧
      semigroupType (H8 m) = 1 := by sorry

def weightedDegree {e : ℕ} (g x : Fin e → ℕ) : ℕ := ∑ i, x i * g i
def IsPresentation {e : ℕ} (d : (Fin e → ℕ) → ℕ)
    (R : Finset ((Fin e → ℕ) × (Fin e → ℕ))) : Prop :=
  ∀ x y, (addConGen (fun a b ↦ (a, b) ∈ R)) x y ↔ d x = d y

theorem exists_presentation_size {e : ℕ} (g : Fin e → ℕ) :
    ∃ n : ℕ, ∃ R, IsPresentation (weightedDegree g) R ∧ R.card = n := by sorry
noncomputable def presentationNumber {e : ℕ} (g : Fin e → ℕ) : ℕ := by
  classical exact Nat.find (exists_presentation_size g)
theorem H8_presentationNumber_lower (m : ℕ) : m-1 ≤ presentationNumber (gen m) := by sorry

end Bresinsky
