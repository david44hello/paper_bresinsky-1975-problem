/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ComponentSupports
import Bresinsky.ComponentBudget
import Mathlib.Tactic.Choose

/-! # Charging the components of one disconnected five-generator fiber -/

@[expose] public section

namespace Bresinsky

/-- The degree occurs in a (2,3) bucket or a nonredundant (2,2) bucket. -/
def HasLargeBucket (g : Fin 5 → ℕ) (h : ℕ) : Prop :=
  (∃ A ∈ Partitions.pairs, Opposed g h A Aᶜ) ∨
  (∃ A B : Finset (Fin 5), ∃ o : Fin 5, {A, B} ∈ Partitions.splits ∧
    o ∉ A ∧ o ∉ B ∧ Nonredundant g h A B o)

/-- Generator indices charged by a pure factorization at this degree. -/
noncomputable def pureIndices {e : ℕ} (g : Fin e → ℕ) (h : ℕ) : Finset (Fin e) := by
  classical exact Finset.univ.filter (PureCharge g h)

@[simp] theorem mem_pureIndices {e : ℕ} (g : Fin e → ℕ) (h : ℕ) (i : Fin e) :
    i ∈ pureIndices g h ↔ PureCharge g h i := by
  classical simp [pureIndices]

/-- The union of these disjoint supports has at most five indices and
contains at least two for each member of the family. -/
private theorem at_most_two_large_supports {ι : Type*} (L : Finset ι) (S : ι → Finset (Fin 5))
    (hdis : (L : Set ι).PairwiseDisjoint S) (hs : ∀ c ∈ L, 2 ≤ (S c).card) : L.card ≤ 2 := by
  classical
  have hcap : (L.biUnion S).card ≤ 5 := by
    simpa using Finset.card_le_card (Finset.subset_univ (L.biUnion S))
  rw [Finset.card_biUnion hdis] at hcap
  have hsum : (∑ c ∈ L, (2 : ℕ)) ≤ ∑ c ∈ L, (S c).card := Finset.sum_le_sum hs
  have htwo : (∑ c ∈ L, (2 : ℕ)) = L.card * 2 := Finset.sum_const_nat (fun _ _ ↦ rfl)
  rw [htwo] at hsum
  omega

open scoped Classical in
/-- In a positive disconnected fiber on five positive generators, the number
of components minus one is bounded by its pure charges and one contribution
if the degree lies in a large bucket. -/
theorem component_card_sub_one_le_pureIndices_add_bucket {g : Fin 5 → ℕ} {h : ℕ}
    (hg : ∀ i, 0 < g i) (hh : 0 < h) (hd : ¬ (presentationFiberGraph g ∅ h).Preconnected) :
    Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1 ≤
      (pureIndices g h).card + (if HasLargeBucket g h then 1 else 0) := by
  classical
  let G := presentationFiberGraph g ∅ h
  letI : Finite (FactorFiber g h) := finite_weightedDegree_fiber hg h
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have maximal_rep (c : G.ConnectedComponent) :
      ∃ x : FactorFiber g h, G.connectedComponentMk x = c ∧ MaximalSupport x := by
    obtain ⟨z, hz⟩ := c.nonempty_supp
    obtain ⟨x, hx, hmax⟩ := exists_maximalSupport z
    exact ⟨x, (SimpleGraph.ConnectedComponent.sound (G := G) hx).symm.trans hz, hmax⟩
  choose rep hrep hmax using maximal_rep
  let S (c : G.ConnectedComponent) := factorSupport (rep c).val
  have separated {c d : G.ConnectedComponent} (hne : c ≠ d) : ¬ G.Reachable (rep c) (rep d) := by
    intro hr
    exact hne ((hrep c).symm.trans ((SimpleGraph.ConnectedComponent.sound (G := G) hr).trans (hrep d)))
  have disjoint_supports {c d : G.ConnectedComponent} (hne : c ≠ d) : Disjoint (S c) (S d) :=
    support_disjoint_of_not_reachable (separated hne)
  let large := Finset.univ.filter (fun c : G.ConnectedComponent ↦ 2 ≤ (S c).card)
  let small := Finset.univ \ large
  have mem_large {c : G.ConnectedComponent} : c ∈ large ↔ 2 ≤ (S c).card := by
    simp [large]
  have htotal : small.card + large.card = Nat.card G.ConnectedComponent := by
    calc
      small.card + large.card = (Finset.univ : Finset G.ConnectedComponent).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ large)
      _ = Nat.card G.ConnectedComponent := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  let idx (c : G.ConnectedComponent) : Fin 5 := (factorSupport_nonempty hh (rep c)).choose
  have hidx (c : G.ConnectedComponent) : idx c ∈ S c := (factorSupport_nonempty hh (rep c)).choose_spec
  have singleton {c : G.ConnectedComponent} (hc : c ∈ small) : S c = {idx c} := by
    have hn : c ∉ large := (Finset.mem_sdiff.mp hc).2
    have hlt : (S c).card < 2 := lt_of_not_ge (fun h₂ ↦ hn (mem_large.mpr h₂))
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (hidx c))
    rw [Finset.card_singleton]
    omega
  have away (x : FactorFiber g h) : ∃ y, ¬ G.Reachable x y := by
    by_contra! hall
    exact hd (fun u v ↦ (hall u).symm.trans (hall v))
  have hsmall : small.card ≤ (pureIndices g h).card := by
    apply Finset.card_le_card_of_injOn idx
    · intro c hc
      obtain ⟨y, hy⟩ := away (rep c)
      exact (mem_pureIndices g h (idx c)).mpr
        (singleton_gives_pureCharge hh (hmax c) (singleton hc) hy)
    · intro c _ d _ heq
      by_contra hne
      apply Finset.disjoint_left.mp (disjoint_supports hne) (hidx c)
      simpa only [heq] using hidx d
  have hlarge : large.card ≤ 2 := by
    apply at_most_two_large_supports large S
    · intro c _ d _ hcd
      exact disjoint_supports hcd
    · intro c hc
      exact mem_large.mp hc
  have bucket_of_two (htwo : 1 < large.card) : HasLargeBucket g h := by
    obtain ⟨c, hc, d, hd', hcd⟩ := Finset.one_lt_card.mp htwo
    exact two_large_components_bucket (hmax c) (hmax d) (separated hcd)
      (mem_large.mp hc) (mem_large.mp hd')
  change Nat.card G.ConnectedComponent - 1 ≤
    (pureIndices g h).card + (if HasLargeBucket g h then 1 else 0)
  by_cases hb : HasLargeBucket g h
  · rw [if_pos hb]
    omega
  · rw [if_neg hb]
    have hle : large.card ≤ 1 := le_of_not_gt (fun ht ↦ hb (bucket_of_two ht))
    omega

end Bresinsky
