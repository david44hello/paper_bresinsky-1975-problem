/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ActualWeightSpace
public import Bresinsky.Fibers
public import Bresinsky.MixedSupports
public import Bresinsky.Partitions
public import Bresinsky.Type
public import Mathlib.Order.Interval.Set.Basic

/-! Statements on graded Tor, sumsets, residues and quartic cardinality bounds. -/

@[expose] public section

namespace Bresinsky

section

open CategoryTheory
variable (K : Type*) [Field K] {e : ℕ} (g : Fin e → ℕ)

example (n h : ℕ) :
    (ActualWeightSpace.actualWeightSpace K g n h : Submodule K (TorRanks.actualTorSpace K g n)) =
      (ActualWeightSpace.actualTorProjector K g n h).range := rfl

example (n h : ℕ) :
    ActualWeightSpace.actualTorProjector K g n h =
      ((ActualWeightSpace.comparison K g n).hom ≫
        HomologicalComplex.homologyMap (ActualWeightSpace.chainProjector K g h) n ≫
        (ActualWeightSpace.comparison K g n).inv).hom := rfl

example (n h : ℕ) (x : (ActualWeightSpace.restrictedComplex K g).X n) :
    ActualWeightSpace.expand K g n ((ActualWeightSpace.chainProjector K g h).f n x) =
      WeightProjection.project K g h (ActualWeightSpace.expand K g n x) :=
  ActualWeightSpace.expand_termProjector K g n h x

example (n h : ℕ) (x : (ActualWeightSpace.restrictedComplex K g).X n) :
    x ∈ ActualWeightSpace.weightTerm K g n h ↔
      ∀ b : WeightProjection.Index g,
        (b.1 : ℕ) + (b.2.map g).sum ≠ h → ActualWeightSpace.expand K g n x b = 0 :=
  ActualWeightSpace.mem_weightTerm_iff K g n h x

end

namespace GradedDivisorRanks

universe u
variable (K : Type u) [Field K]

theorem y1_finrank (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    Module.finrank K (ActualWeightSpace.actualWeightSpace K (gen m) 2 (Fibers.y1 m k)) = 1 := by
  sorry

theorem y2_finrank (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) :
    Module.finrank K (ActualWeightSpace.actualWeightSpace K (gen m) 3 (Fibers.y2 m k)) = 1 := by
  sorry

end GradedDivisorRanks

namespace Sumset

def sumset (m L : ℤ) : Set ℤ :=
  {u | ∃ a b c d : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a + b + c + d = L ∧ u = b*m + c*(m+1) + d*(2*m+1)}

def gapTriangle (m : ℤ) : Set ℤ :=
  {u | ∃ a b : ℤ, 0 ≤ a ∧ a ≤ m-2 ∧ a+1 ≤ b ∧ b ≤ m-1 ∧ u = a*m+b}

def reflect (c : ℤ) (T : Set ℤ) : Set ℤ := {u | c-u ∈ T}

theorem mem_sumset_iff {m L u : ℤ} :
    u ∈ sumset m L ↔ ∃ q s : ℤ, u = q*m+s ∧ 0 ≤ q ∧ q ≤ 2*L ∧
      max 0 (q-L) ≤ s ∧ s ≤ min q L := by
  sorry

theorem not_gap_of_repr {m x Q R : ℤ} (hm : 2 ≤ m) (hx : x = Q*m+R)
    (hR : 0 ≤ R) (hRQ : R ≤ Q) : x ∉ gapTriangle m := by
  sorry

theorem sumset_inter_gaps {m L : ℤ} (hm : 2 ≤ m) :
    sumset m L ∩ gapTriangle m = ∅ ∧
    sumset m L ∩ reflect (L*(2*m+1)) (gapTriangle m) = ∅ := by
  sorry

theorem sumset_eq_interval_diff {m L : ℤ} (hm : 2 ≤ m) (hL : m ≤ L) :
    sumset m L = Set.Icc (0 : ℤ) (L*(2*m+1)) \
      (gapTriangle m ∪ reflect (L*(2*m+1)) (gapTriangle m)) := by
  sorry

theorem gap_reflection_iff {m v : ℤ} (hm : 2 ≤ m) (hv : v ∈ Set.Icc (0 : ℤ) (m^2-m-1)) :
    v ∈ gapTriangle m ↔ (m^2-m-1)-v ∉ gapTriangle m := by
  sorry

theorem short_sum_reflection_not_gap {m L u : ℤ} (hm : 2 ≤ m) (hL : 0 ≤ L ∧ L ≤ m-1)
    (hu : u ∈ sumset m L) : (2*m^2-1)-u ∉ gapTriangle m := by
  sorry

end Sumset

namespace ResidueDecomposition

open Sumset (sumset gapTriangle)

def representatives (m : ℤ) : Set ℤ :=
  {d | (∃ c : ℤ, 0 ≤ c ∧ c ≤ m ∧ d = c*(m+1)) ∨
       (∃ q : ℤ, 1 ≤ q ∧ q ≤ m ∧ d = q*m)}

theorem bounds {m d : ℤ} (hm : 2 ≤ m) (hd : d ∈ representatives m) :
    0 ≤ d ∧ d ≤ m*(m+1) := by
  sorry

theorem reflected {m d : ℤ} (hd : d ∈ representatives m) :
    m*(m+1)-d ∈ representatives m := by
  sorry

theorem complete_residue_system (m z : ℤ) (hm : 2 ≤ m) :
    ∃! d : ℤ, d ∈ representatives m ∧ (2*m+1) ∣ d-z := by
  sorry

theorem unique_length (m u : ℤ) (hm : 2 ≤ m) :
    ∃! L : ℤ, L*(2*m+1)-u ∈ representatives m := by
  sorry

theorem mem_sumset_of_residue {m u L : ℤ} (hm : 2 ≤ m) (hu : 0 ≤ u)
    (hg : u ∉ gapTriangle m) (hd : L*(2*m+1)-u ∈ representatives m) :
    0 ≤ L ∧ u ∈ sumset m L := by
  sorry

end ResidueDecomposition

abbrev ValidBlockPair (A B : Partitions.Block) (o : Partitions.Vertex) : Prop :=
  A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧ o ∉ A ∧ o ∉ B

namespace MixedQuartic

theorem mixed_union_bound_all_partitions (n : Fin 5 → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range n))) (s : Finset ℕ)
    {A B : Partitions.Block} {o : Fin 5} (valid : ValidBlockPair A B o)
    (hs : ∀ h ∈ s, InMixed n h A B o) :
    s.card ≤ 4 * semigroupType (AddSubmonoid.closure (Set.range n)) ^ 4 := by
  sorry

end MixedQuartic

namespace BothSideRows

abbrev spanOf (n : Fin 5 → ℕ) := AddSubmonoid.closure (Set.range n)

end BothSideRows

namespace NonredundantQuartic

open BothSideRows (spanOf)

theorem proposition_M3 {n : Fin 5 → ℕ} (hc : HasConductor (spanOf n))
    {A B : Partitions.Block} {o : Fin 5} (hv : ValidBlockPair A B o) :
    {h : ℕ | Nonredundant n h A B o}.ncard ≤ 3 * semigroupType (spanOf n) ^ 4 := by
  sorry

end NonredundantQuartic
end Bresinsky
