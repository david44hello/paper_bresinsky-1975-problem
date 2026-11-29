/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CubeBox
public import Bresinsky.Fibers
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cube margins and squarefree divisor faces in Section 4 -/

@[expose] public section

namespace Bresinsky.Cone

private theorem one_vertex_counts (r p q : ℕ) (hr : r ≤ 1) (hp : p ≤ 1) (hq : q ≤ 1) :
    ∃ c : Fin 8 → ℕ, length8 c = 1 ∧ upperCount c = r ∧ firstCount c = p ∧
      secondCount c = q := by
  refine ⟨fun i => if i.val = p + 2*q + 4*r then 1 else 0, ?_⟩
  interval_cases r <;> interval_cases p <;> interval_cases q <;> decide

/-- Every cone point is realized with its specified counts, including when its
weight agrees with the weight of another cone point. -/
theorem exists_cube_counts (L r p q : ℕ) (hr : r ≤ L) (hp : p ≤ L) (hq : q ≤ L) :
    ∃ c : Fin 8 → ℕ, length8 c = L ∧ upperCount c = r ∧ firstCount c = p ∧
      secondCount c = q := by
  induction L generalizing r p q with
  | zero =>
    obtain rfl : r = 0 := by omega
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    exact ⟨fun _ => 0, rfl, rfl, rfl, rfl⟩
  | succ L ih =>
    obtain ⟨v, hv, hvr, hvp, hvq⟩ := one_vertex_counts (min r 1) (min p 1) (min q 1)
      (min_le_right ..) (min_le_right ..) (min_le_right ..)
    obtain ⟨c, hc, hcr, hcp, hcq⟩ := ih (r-1) (p-1) (q-1) (by omega) (by omega) (by omega)
    have split_count (n : ℕ) : n - 1 + min n 1 = n := by omega
    have er := split_count r
    have ep := split_count p
    have eq' := split_count q
    refine ⟨fun i => c i + v i, ?_⟩
    simp only [length8, upperCount, firstCount, secondCount] at hv hvr hvp hvq hc hcr hcp hcq ⊢
    constructor
    · omega
    exact ⟨by omega, by omega, by omega⟩

/-- The three bit-one sets in weight order: layer, m, m + 1. -/
def highBits : Finset (Fin 8) := {4, 5, 6, 7}
def firstBits : Finset (Fin 8) := {1, 3, 5, 7}
def secondBits : Finset (Fin 8) := {2, 3, 6, 7}

def ones (I B : Finset (Fin 8)) : ℕ := (I ∩ B).card

private def bit (B : Finset (Fin 8)) (i : Fin 8) : ℕ := if i ∈ B then 1 else 0

private theorem gen_bits (m : ℕ) (i : Fin 8) :
    gen m i = base m + bit highBits i * layer m + bit firstBits i * m +
      bit secondBits i * (m + 1) := by
  fin_cases i <;> norm_num [gen, bit, highBits, firstBits, secondBits] <;> ring

private theorem sum_bit (I B : Finset (Fin 8)) :
    (∑ i ∈ I, bit B i) = ones I B := by
  simp [bit, ones, Finset.sum_ite_mem]

/-- The degree of the squarefree product on I uses one copy of every vertex in I. -/
theorem face_sum_eq_box (m : ℕ) (I : Finset (Fin 8)) :
    (∑ i ∈ I, gen m i) =
      boxValue m I.card (ones I highBits) (ones I firstBits) (ones I secondBits) := by
  simp only [gen_bits, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bit,
    Finset.sum_const, Nat.nsmul_eq_mul, boxValue]

/-- The squarefree divisor complex of the actual eight-generator monoid. -/
def DivisorFace (m h : ℕ) (I : Finset (Fin 8)) : Prop :=
  ∃ x ∈ H8 m, (∑ i ∈ I, gen m i) + x = h

/-- A face consumes one slot per vertex. For each bit it must leave enough
slots for both the remaining ones and the remaining zeros. -/
def Fits (I : Finset (Fin 8)) (L r p q : ℕ) : Prop :=
  I.card ≤ L ∧
  ones I highBits ≤ r ∧ I.card + r ≤ L + ones I highBits ∧
  ones I firstBits ≤ p ∧ I.card + p ≤ L + ones I firstBits ∧
  ones I secondBits ≤ q ∧ I.card + q ≤ L + ones I secondBits

instance (I : Finset (Fin 8)) (L r p q : ℕ) : Decidable (Fits I L r p q) := by
  unfold Fits
  infer_instance

private theorem box_add (m L r p q l a b c : ℕ) :
    boxValue m (L+l) (r+a) (p+b) (q+c) = boxValue m L r p q + boxValue m l a b c := by
  unfold boxValue
  ring

/-- Cone-fiber criterion. The inequalities in Fits are equivalent to having
a complementary box with nonnegative coordinates and bounded margins. -/
theorem divisorFace_iff_box (m h : ℕ) (I : Finset (Fin 8)) :
    DivisorFace m h I ↔ ∃ L r p q : ℕ,
      (r ≤ L ∧ p ≤ L ∧ q ≤ L ∧ boxValue m L r p q = h) ∧ Fits I L r p q := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨l, a, b, c, ha, hb, hc, rfl⟩ := mem_iff_box.mp hx
    have bound (B : Finset (Fin 8)) : ones I B ≤ I.card :=
      Finset.card_le_card Finset.inter_subset_left
    refine ⟨I.card + l, ones I highBits + a, ones I firstBits + b, ones I secondBits + c,
      ⟨Nat.add_le_add (bound _) ha, Nat.add_le_add (bound _) hb,
        Nat.add_le_add (bound _) hc, ?_⟩, ?_⟩
    · rw [box_add, ← face_sum_eq_box, he]
    · unfold Fits
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨L, r, p, q, ⟨_, _, _, he⟩, hfit⟩
    obtain ⟨hlen, hr, hr', hp, hp', hq, hq'⟩ := hfit
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hlen
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hq
    refine ⟨boxValue m l a b c, box_mem m l a b c (by omega) (by omega) (by omega), ?_⟩
    rw [face_sum_eq_box, ← box_add, ← hl, ← ha, ← hb, ← hc, he]

/-- Any fiber consisting of the two indicated points gives the union of their face sets. -/
theorem divisorFace_iff_two_points (m h L k p₀ q₀ p₁ q₁ : ℕ) (I : Finset (Fin 8))
    (fiber : ∀ n r p q : ℕ, (r ≤ n ∧ p ≤ n ∧ q ≤ n ∧ boxValue m n r p q = h) ↔
      n = L ∧ r = k ∧ ((p = p₀ ∧ q = q₀) ∨ (p = p₁ ∧ q = q₁))) :
    DivisorFace m h I ↔ Fits I L k p₀ q₀ ∨ Fits I L k p₁ q₁ := by
  rw [divisorFace_iff_box]
  constructor
  · rintro ⟨n, r, p, q, hf, hfit⟩
    obtain ⟨hn, hr, hleft | hright⟩ := (fiber n r p q).mp hf
    · exact Or.inl (by simpa only [hn, hr, hleft.1, hleft.2] using hfit)
    · exact Or.inr (by simpa only [hn, hr, hright.1, hright.2] using hfit)
  · rintro (hfit | hfit)
    · exact ⟨L, k, p₀, q₀, (fiber L k p₀ q₀).mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, hfit⟩
    · exact ⟨L, k, p₁, q₁, (fiber L k p₁ q₁).mpr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩, hfit⟩

def evenVertices : Finset (Fin 8) := {0, 2, 4, 6}

/-- The two triangles common to both descriptions. -/
def TriangleFace (I : Finset (Fin 8)) : Prop :=
  I ⊆ {0, 1, 5} ∨ I ⊆ {1, 4, 5}

/-- The four simplices obtained by adjoining one odd vertex to the even vertices. -/
def ExtendedEvenFace (I : Finset (Fin 8)) : Prop :=
  ∃ j ∈ firstBits, I ⊆ insert j evenVertices

instance (I : Finset (Fin 8)) : Decidable (TriangleFace I) := by
  unfold TriangleFace
  infer_instance

instance (I : Finset (Fin 8)) : Decidable (ExtendedEvenFace I) := by
  unfold ExtendedEvenFace
  infer_instance

-- Each converse uses the smallest required capacities for its facets.
-- Check the six implications separately over the 256 members of the powerset.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem finite_face_tests : ∀ I : Finset (Fin 8),
    ((ones I firstBits = 0 → I ⊆ evenVertices) ∧
      (I ⊆ evenVertices → Fits I 5 2 0 3)) ∧
    ((ones I secondBits = 0 ∧ I.card ≤ ones I firstBits + 1 → TriangleFace I) ∧
      (TriangleFace I → Fits I 5 2 4 0)) ∧
    ((ones I firstBits ≤ 1 → ExtendedEvenFace I) ∧
      (ExtendedEvenFace I → Fits I 7 3 1 4)) := by
  intro I
  have hI : I ∈ (Finset.univ : Finset (Fin 8)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ I)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    revert hI <;> revert I <;> decide +kernel

/-- Faces at the first point above y₁. -/
theorem fits_y1_even_iff (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m)
    (I : Finset (Fin 8)) : Fits I (m+2) k 0 m ↔ I ⊆ evenVertices := by
  obtain ⟨necessary, sufficient⟩ := (finite_face_tests I).1
  constructor
  · intro hf
    unfold Fits at hf
    exact necessary (by omega)
  · intro hI
    have hs := sufficient hI
    unfold Fits at hs ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Faces at the second point in either fiber. There is one zero slot for
the first bit, and every second bit is zero. -/
theorem fits_triangles_iff (t k : ℕ) (ht : 4 ≤ t) (hk : 2 ≤ k) (hgap : k + 3 ≤ t + 1)
    (I : Finset (Fin 8)) : Fits I (t+1) k t 0 ↔ TriangleFace I := by
  obtain ⟨necessary, sufficient⟩ := (finite_face_tests I).2.1
  constructor
  · intro hf
    unfold Fits at hf
    exact necessary ⟨by omega, by omega⟩
  · intro hI
    have hs := sufficient hI
    unfold Fits at hs ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Faces at the first point above y₂. -/
theorem fits_y2_extended_iff (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m)
    (I : Finset (Fin 8)) : Fits I (m+3) k 1 m ↔ ExtendedEvenFace I := by
  obtain ⟨necessary, sufficient⟩ := (finite_face_tests I).2.2
  constructor
  · intro hf
    unfold Fits at hf
    exact necessary (by omega)
  · intro hI
    have hs := sufficient hI
    unfold Fits at hs ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The divisor complex at y₁ is the even tetrahedron together with the two triangles. -/
theorem y1_divisorFace_iff (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m)
    (I : Finset (Fin 8)) :
    DivisorFace m (Fibers.y1 m k) I ↔ I ⊆ evenVertices ∨ TriangleFace I := by
  apply (divisorFace_iff_two_points m _ (m+2) k 0 m (m+1) 0 I
    (Fibers.y1_fiber_iff m k hm hk hkm)).trans
  exact or_congr (fits_y1_even_iff m k hm hk hkm I)
    (fits_triangles_iff (m+1) k (by omega) hk (by omega) I)

/-- The divisor complex at y₂ is the four extended even simplices together
with the same two triangles. -/
theorem y2_divisorFace_iff (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m)
    (I : Finset (Fin 8)) :
    DivisorFace m (Fibers.y2 m k) I ↔ ExtendedEvenFace I ∨ TriangleFace I := by
  apply (divisorFace_iff_two_points m _ (m+3) k 1 m (m+2) 0 I
    (Fibers.y2_fiber_iff m k hm hk hkm)).trans
  exact or_congr (fits_y2_extended_iff m k hm hk hkm I)
    (fits_triangles_iff (m+2) k (by omega) (by omega) (by omega) I)

end Bresinsky.Cone
