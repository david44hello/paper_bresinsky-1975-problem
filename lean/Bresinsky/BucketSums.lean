/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Pure5Local
public import Bresinsky.ComponentBudget
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting exceptional generators and degrees in the support partitions -/

@[expose] public section

namespace Bresinsky

open Partitions (Block Split pairs splits)

/-- The two blocks of a (2,2) partition are unordered. Their omitted index
is determined once they are disjoint two-element blocks on five vertices. -/
def Occupies22 (g : Fin 5 → ℕ) (h : ℕ) (p : Split) : Prop :=
  ∃ A B : Block, ∃ o : Fin 5, {A, B} = p ∧ o ∉ A ∧ o ∉ B ∧ Nonredundant g h A B o

noncomputable def bucket22 (g : Fin 5 → ℕ) (D : Finset ℕ) (p : Split) : Finset ℕ := by
  classical exact D.filter (fun h => Occupies22 g h p)

noncomputable def bucket23 (g : Fin 5 → ℕ) (D : Finset ℕ) (A : Block) : Finset ℕ := by
  classical exact D.filter (fun h => Opposed g h A Aᶜ)

/-- Sum first over generator indices. Each column of the incidence table
has at most one nonzero entry by uniqueness of the charged degree. -/
theorem sum_exceptionalIndices_le {e : ℕ} (g : Fin e → ℕ) (D : Finset ℕ) :
    ∑ h ∈ D, (pureIndices g h).card ≤ e := by
  classical
  have hone (i : Fin e) : (D.filter (fun h => PureCharge g h i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro h hh k hk
    exact pureCharge_unique (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp hk).2
  calc
    (∑ h ∈ D, (pureIndices g h).card) =
        ∑ h ∈ D, ∑ i : Fin e, if PureCharge g h i then 1 else 0 := by
          simp only [pureIndices, Finset.card_filter]
    _ = ∑ i : Fin e, ∑ h ∈ D, if PureCharge g h i then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin e, (D.filter (fun h => PureCharge g h i)).card := by
          simp only [Finset.card_filter]
    _ ≤ ∑ _i : Fin e, 1 := Finset.sum_le_sum fun i _ => hone i
    _ = e := by simp

/-- All degrees requiring an extra relation occur in the union of the
actual occupied buckets. A degree occurring more than once can be charged once. -/
theorem charged_degrees_le_buckets (g : Fin 5 → ℕ) (D T : Finset ℕ) (ht : T ⊆ D)
    (hT : ∀ h ∈ T, (∃ A ∈ pairs, Opposed g h A Aᶜ) ∨
      (∃ A B : Block, ∃ o : Fin 5, {A, B} ∈ splits ∧ o ∉ A ∧ o ∉ B ∧ Nonredundant g h A B o)) :
    T.card ≤ (∑ p ∈ splits, (bucket22 g D p).card) + ∑ A ∈ pairs, (bucket23 g D A).card := by
  classical
  have sub : T ⊆ (splits.biUnion (bucket22 g D)) ∪ (pairs.biUnion (bucket23 g D)) := by
    intro h hh
    rcases hT h hh with ⟨A, hA, ho⟩ | ⟨A, B, o, hp, hoa, hob, hn⟩
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨A, hA, Finset.mem_filter.mpr ⟨ht hh, ho⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨{A, B}, hp, Finset.mem_filter.mpr ⟨ht hh, A, B, o, rfl, hoa, hob, hn⟩⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))

/-- Sum the local component inequalities. An exceptional generator contributes
once across all degrees, and a degree in T needs just one additional charge. -/
theorem sum_local_charges (g : Fin 5 → ℕ) (D T : Finset ℕ) (ht : T ⊆ D)
    (hT : ∀ h ∈ T, (∃ A ∈ pairs, Opposed g h A Aᶜ) ∨
      (∃ A B : Block, ∃ o : Fin 5, {A, B} ∈ splits ∧ o ∉ A ∧ o ∉ B ∧ Nonredundant g h A B o))
    (hloc : ∀ h ∈ D, Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1 ≤
      (pureIndices g h).card + if h ∈ T then 1 else 0) :
    (∑ h ∈ D, (Nat.card (presentationFiberGraph g ∅ h).ConnectedComponent - 1)) ≤
      5 + (∑ p ∈ splits, (bucket22 g D p).card) + ∑ A ∈ pairs, (bucket23 g D A).card := by
  classical
  have hcount : D.filter (fun h => h ∈ T) = T := by
    ext h
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hh => ⟨ht hh, hh⟩⟩
  have htSum : (∑ h ∈ D, if h ∈ T then 1 else 0) = T.card := by
    rw [← Finset.card_filter, hcount]
  have htot := Finset.sum_le_sum hloc
  rw [Finset.sum_add_distrib, htSum] at htot
  have hpure := sum_exceptionalIndices_le g D
  have hbuckets := charged_degrees_le_buckets g D T ht hT
  omega

private theorem zero_fiber_preconnected {g : Fin 5 → ℕ} (hg : ∀ i, 0 < g i) :
    (presentationFiberGraph g ∅ 0).Preconnected := by
  have hz (x : FactorFiber g 0) (i : Fin 5) : x.val i = 0 := by
    have hx : x.val i * g i ≤ weightedDegree g x.val :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j * g j)) (Finset.mem_univ i)
    rw [x.property] at hx
    exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp hx)).resolve_right (Nat.ne_of_gt (hg i))
  intro x y
  have he : x = y := Subtype.ext (funext fun i => (hz x i).trans (hz y i).symm)
  subst y
  exact SimpleGraph.Reachable.rfl

/-- The pure-five accounting lemma of the focused paper. The left side is
the minimum size of a finite presentation of the true degree kernel; the
right side counts occupied support buckets among the disconnected fibers. -/
theorem pure_five_accounting {g : Fin 5 → ℕ} (hg : ∀ i, 0 < g i)
    (hc : HasConductor (AddSubmonoid.closure (Set.range g))) :
    let D := (finite_disconnected_degrees g hc).toFinset
    presentationNumber g ≤
      5 + (∑ p ∈ splits, (bucket22 g D p).card) + ∑ A ∈ pairs, (bucket23 g D A).card := by
  classical
  let D := (finite_disconnected_degrees g hc).toFinset
  let T := D.filter (HasLargeBucket g)
  apply (presentationNumber_le_disconnected_component_sum hg hc).trans
  apply sum_local_charges g D T (Finset.filter_subset ..)
  · intro h hh
    exact (Finset.mem_filter.mp hh).2
  · intro h hh
    have hdisc := (finite_disconnected_degrees g hc).mem_toFinset.mp hh
    have hpos : 0 < h := by
      by_contra! hzero
      have heq : h = 0 := by omega
      subst h
      exact hdisc (zero_fiber_preconnected hg)
    have hlocal := component_card_sub_one_le_pureIndices_add_bucket hg hpos hdisc
    simpa only [T, Finset.mem_filter, hh, true_and] using hlocal

end Bresinsky
