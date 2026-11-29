/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedSupports
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Moscariello's comparison of two overlapping RF rows

Rows are natural factorization vectors for the signed translate f + gᵢ.
Lemma 14 compares rows i and p with positive supports {j,k} and {j,q}.
Only k and q must be distinct across the rows. In particular q may be i,
and k may be p. All PF comparisons take place in the integers.
-/

@[expose] public section

namespace Bresinsky.RFComparison

abbrev Row := Fin 5 → ℕ

def Factors (g : Row) (f : ℤ) (i : Fin 5) (x : Row) : Prop :=
  (weightedDegree g x : ℤ) = f + (g i : ℤ)

/-- The structural input for a bad PF number, quantified over every choice
of a row for each translate. -/
def BadRows (g : Row) (f : ℤ) : Prop :=
  ∀ (i : Fin 5) (x : Row), Factors g f i x → (factorSupport x).card = 2 ∧ x i = 0

structure Overlap (g : Row) (f : ℤ) (i j k p q : Fin 5) (x y : Row) : Prop where
  first_degree : Factors g f i x
  second_degree : Factors g f p y
  first_support : factorSupport x = {j, k}
  second_support : factorSupport y = {j, q}

variable {g x y x' y' : Row} {S : AddSubmonoid ℕ} {f f' : ℤ} {i j k p q : Fin 5}

theorem Overlap.swap (a : Overlap g f i j k p q x y) : Overlap g f p j q i k y x :=
  ⟨a.second_degree, a.first_degree, a.second_support, a.first_support⟩

private theorem pair_distinct {w : Row} {u v : Fin 5} (hc : (factorSupport w).card = 2)
    (hs : factorSupport w = {u, v}) : u ≠ v := by
  intro he
  rw [hs, he] at hc
  simp at hc

private theorem pair_value {w : Row} {r u v : Fin 5} (hw : Factors g f r w)
    (hs : factorSupport w = {u, v}) (huv : u ≠ v) :
    (w u : ℤ) * g u + (w v : ℤ) * g v = f + g r := by
  classical
  have natValue : weightedDegree g w = w u * g u + w v * g v := by
    calc
      weightedDegree g w = ∑ t ∈ ({u, v} : Finset (Fin 5)), w t * g t := by
        unfold weightedDegree
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        have hn : ¬ 0 < w t := by
          intro hp
          have hm := (mem_factorSupport w t).mpr hp
          rw [hs] at hm
          exact ht hm
        simp [show w t = 0 by omega]
      _ = _ := by simp [huv]
  change (weightedDegree g w : ℤ) = f + g r at hw
  simpa only [natValue, Nat.cast_add, Nat.cast_mul] using hw

private theorem degree_single (g : Row) (u : Fin 5) (c : ℕ) :
    weightedDegree g (Pi.single u c) = c * g u := by
  classical
  simp [weightedDegree, Pi.single_apply, ite_mul]

/-- Equations (2) and (3). When the q coefficient of y covers that of y',
use the difference of the two primed equations in the unprimed p-row. -/
private theorem force_q_equal (bad : BadRows g f) (a : Overlap g f i j k p q x y)
    (b : Overlap g f' i j k p q x' y') (hkq : k ≠ q)
    (ord : y' j ≤ x' j) (covers : y' q ≤ y q) : y q = y' q := by
  classical
  have hjk := pair_distinct (bad i x a.first_degree).1 a.first_support
  have hjq := pair_distinct (bad p y a.second_degree).1 a.second_support
  have ay := pair_value a.second_degree a.second_support hjq
  have bx := pair_value b.first_degree b.first_support hjk
  have primeY := pair_value b.second_degree b.second_support hjq

  let c := y j + (x' j - y' j)
  let d := y q - y' q
  let z : Row := Pi.single j c + Pi.single k (x' k) + Pi.single q d
  have hz : Factors g f i z := by
    change (weightedDegree g (Pi.single j c + Pi.single k (x' k) + Pi.single q d) : ℤ) =
      f + g i
    simp only [weightedDegree_add, degree_single, c, d, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub ord, Nat.cast_sub covers]
    linear_combination ay + bx - primeY

  have yj : 0 < y j := (mem_factorSupport y j).mp (by rw [a.second_support]; simp)
  have xk : 0 < x' k := (mem_factorSupport x' k).mp (by rw [b.first_support]; simp)
  have zJ : z j = c := by simp [z, Pi.single_apply, hjk, hjk.symm, hjq, hjq.symm]
  have zK : z k = x' k := by simp [z, Pi.single_apply, hjk, hjk.symm, hkq, hkq.symm]
  have zQ : z q = d := by simp [z, Pi.single_apply, hjq, hjq.symm, hkq, hkq.symm]
  have pairSub : ({j, k} : Finset (Fin 5)) ⊆ factorSupport z := by
    apply Finset.insert_subset
    · apply (mem_factorSupport z j).mpr
      rw [zJ]
      exact lt_of_lt_of_le yj (Nat.le_add_right _ _)
    · apply Finset.singleton_subset_iff.mpr
      exact (mem_factorSupport z k).mpr (by rw [zK]; exact xk)
  have supportEq : ({j, k} : Finset (Fin 5)) = factorSupport z := by
    apply Finset.eq_of_subset_of_card_le pairSub
    rw [(bad i z hz).1]
    simp [hjk]
  have noQ : ¬ 0 < z q := by
    intro h
    have hmem := (mem_factorSupport z q).mpr h
    rw [← supportEq] at hmem
    simpa [hjq.symm, hkq.symm] using hmem
  rw [zQ] at noQ
  dsimp only [d] at noQ
  omega

/-- Comparable coefficients of one semigroup generator cannot distinguish
two PF numbers with the same remaining signed summand. -/
private theorem eq_on_ray {m a b : ℕ} {t : ℤ} (hm : m ∈ S)
    (hf : IsPseudoFrobenius S f) (hf' : IsPseudoFrobenius S f')
    (fa : f = (a : ℤ)*m+t) (fb : f' = (b : ℤ)*m+t) (hab : a ≤ b) : f = f' := by
  let d := (b-a)*m
  have hd : d ∈ S := by simpa only [d, Nat.nsmul_eq_mul] using S.nsmul_mem hm (b-a)
  have cast : (d : ℤ) = ((b : ℤ)-a)*m := by simp only [d, Nat.cast_mul, Nat.cast_sub hab]
  have shift : f' = f+(d : ℤ) := by rw [fb, fa, cast]; ring
  by_cases hz : d = 0
  · simpa [hz] using shift.symm
  · exact (hf'.1 (by rw [shift]; exact hf.2 d hd (Nat.pos_of_ne_zero hz))).elim

/-- Lemma 14 in its printed orientation. The bad-row cardinalities already
imply j ≠ k and j ≠ q. Membership of the shared generator suffices for the
final PF comparison. -/
theorem eq_of_ge (hj : g j ∈ S) (hkq : k ≠ q)
    (hf : IsPseudoFrobenius S f) (hf' : IsPseudoFrobenius S f')
    (bad : BadRows g f) (bad' : BadRows g f')
    (a : Overlap g f i j k p q x y) (b : Overlap g f' i j k p q x' y')
    (ord : y j ≤ x j) (ord' : y' j ≤ x' j) : f = f' := by
  have same : y q = y' q := by
    rcases le_total (y' q) (y q) with h | h
    · exact force_q_equal bad a b hkq ord' h
    · exact (force_q_equal bad' b a hkq ord h).symm
  have hjq := pair_distinct (bad p y a.second_degree).1 a.second_support
  have ay := pair_value a.second_degree a.second_support hjq
  have primeY := pair_value b.second_degree b.second_support hjq
  rw [← same] at primeY
  let t : ℤ := (y q : ℤ)*g q - g p
  have fa : f = (y j : ℤ)*g j + t := by dsimp only [t]; linear_combination -ay
  have fb : f' = (y' j : ℤ)*g j + t := by dsimp only [t]; linear_combination -primeY
  rcases le_total (y j) (y' j) with h | h
  · exact eq_on_ray hj hf hf' fa fb h
  · exact (eq_on_ray hj hf' hf fb fa h).symm

/-- Either common weak ordering of the shared coefficients gives equality. -/
theorem eq_of_same_order (hj : g j ∈ S) (hkq : k ≠ q)
    (hf : IsPseudoFrobenius S f) (hf' : IsPseudoFrobenius S f')
    (bad : BadRows g f) (bad' : BadRows g f')
    (a : Overlap g f i j k p q x y) (b : Overlap g f' i j k p q x' y')
    (order : (y j ≤ x j ∧ y' j ≤ x' j) ∨ (x j ≤ y j ∧ x' j ≤ y' j)) : f = f' := by
  rcases order with h | h
  · exact eq_of_ge hj hkq hf hf' bad bad' a b h.1 h.2
  · exact eq_of_ge hj hkq.symm hf hf' bad bad' a.swap b.swap h.1 h.2

/-- A fixed configuration fiber has at most two members as soon as it
supplies this one common overlap. Its two classes are determined by the
comparison at j, with ties assigned to the first class. -/
theorem fiber_card_le_two (s : Finset ℤ) (hj : g j ∈ S) (hkq : k ≠ q)
    (pf : ∀ f ∈ s, IsPseudoFrobenius S f) (bad : ∀ f ∈ s, BadRows g f)
    (rows : ∀ f ∈ s, ∃ x y : Row, Overlap g f i j k p q x y) : s.card ≤ 2 := by
  classical
  have witnesses (d : ↥s) := rows d.val d.property
  choose x y valid using witnesses
  let dir (d : ↥s) : Bool := decide (y d j ≤ x d j)
  have inj : Function.Injective dir := by
    intro d e eq
    apply Subtype.ext
    apply eq_of_same_order hj hkq (pf _ d.property) (pf _ e.property)
      (bad _ d.property) (bad _ e.property) (valid d) (valid e)
    by_cases hd : y d j ≤ x d j <;> by_cases he : y e j ≤ x e j
    · exact Or.inl ⟨hd, he⟩
    · simp [dir, hd, he] at eq
    · simp [dir, hd, he] at eq
    · exact Or.inr ⟨by omega, by omega⟩
  calc
    s.card = Fintype.card ↥s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card Bool := Fintype.card_le_of_injective dir inj
    _ = 2 := by decide

end Bresinsky.RFComparison
