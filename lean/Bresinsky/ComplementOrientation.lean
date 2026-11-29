/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-! # Complementary faces and the transpose of the ordered simplex boundary

The vertices are numbered from zero. Boundary coefficients take the source
face first and the target face second. Complementation reverses this order.
The empty face is included, so deleting the sole vertex of a singleton has
coefficient one. All identities hold over any commutative ring.
-/

@[expose] public section

namespace Bresinsky.ComplementOrientation

variable {e : ℕ}

/-- Number of vertices of I strictly preceding v in the ambient order. -/
def lowerCount (I : Finset (Fin e)) (v : Fin e) : ℕ :=
  (I.filter (fun u => u < v)).card

/-- The exponent is the position in the increasing enumeration of the face. -/
theorem lowerCount_orderEmbOfFin (I : Finset (Fin e)) (p : Fin I.card) :
    lowerCount I (I.orderEmbOfFin rfl p) = p.val := by
  let f := I.orderEmbOfFin (k := I.card) rfl
  have himage : (Finset.Iio p).map f.toEmbedding = I.filter (fun u => u < f p) := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_filter.mpr ⟨I.orderEmbOfFin_mem rfl i, f.strictMono (Finset.mem_Iio.mp hi)⟩
    · intro hv
      obtain ⟨hI, hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨i, hi⟩ := (I.orderIsoOfFin (k := I.card) rfl).surjective ⟨v, hI⟩
      have hiv : f i = v := congrArg (fun a : I => a.val) hi
      have hbefore : f i < f p := by rwa [hiv]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_Iio.mpr (f.lt_iff_lt.mp hbefore), hiv⟩
  change (I.filter (fun u => u < f p)).card = p.val
  rw [← himage, Finset.card_map, Fin.card_Iio]

/-- Below v, a vertex belongs to exactly one of I and the complement of I.erase v. -/
theorem lowerCount_add_compl_erase (I : Finset (Fin e)) (v : Fin e) :
    lowerCount I v + lowerCount (I.erase v)ᶜ v = v.val := by
  have restrict (A : Finset (Fin e)) :
      A.filter (fun u => u < v) = (Finset.Iio v).filter (fun u => u ∈ A) := by
    ext u
    simp [and_comm]
  have other : (Finset.Iio v).filter (fun u => u ∈ (I.erase v)ᶜ) =
      (Finset.Iio v).filter (fun u => u ∉ I) := by
    ext u
    by_cases hu : u < v
    · simp [hu, ne_of_lt hu]
    · simp [hu]
  unfold lowerCount
  rw [restrict I, restrict (I.erase v)ᶜ, other, Finset.card_filter_add_card_filter_not, Fin.card_Iio]

/-- A deletion I → J at v is exactly the complementary deletion Jᶜ → Iᶜ at v. -/
theorem deletion_compl_iff (I J : Finset (Fin e)) (v : Fin e) :
    (v ∈ I ∧ I.erase v = J) ↔ (v ∈ Jᶜ ∧ Jᶜ.erase v = Iᶜ) := by
  have forward (A B : Finset (Fin e)) (hd : v ∈ A ∧ A.erase v = B) :
      v ∈ Bᶜ ∧ Bᶜ.erase v = Aᶜ := by
    obtain ⟨hv, rfl⟩ := hd
    have hnot : v ∉ Aᶜ := fun hc => (Finset.mem_compl.mp hc) hv
    exact ⟨by simp, by rw [Finset.compl_erase, Finset.erase_insert hnot]⟩
  constructor
  · exact forward I J
  · intro hd
    simpa only [compl_compl] using forward Jᶜ Iᶜ hd

variable (R : Type*) [CommRing R]

def orientation (I : Finset (Fin e)) : R := (-1 : R) ^ (∑ u ∈ I, u.val)

private theorem sign_square (a : ℕ) : (-1 : R)^a * (-1 : R)^a = 1 := by
  rw [← mul_pow]
  simp

theorem orientation_square (I : Finset (Fin e)) : orientation R I * orientation R I = 1 :=
  sign_square R _

theorem orientation_erase (I : Finset (Fin e)) {v : Fin e} (hv : v ∈ I) :
    orientation R I = orientation R (I.erase v) * (-1 : R)^v.val := by
  unfold orientation
  rw [← pow_add, Finset.sum_erase_add I (fun u => u.val) hv]

/-- Contribution of the vertex v to the boundary entry at (I,J). -/
def coeffAt (I J : Finset (Fin e)) (v : Fin e) : R :=
  if v ∈ I ∧ I.erase v = J then (-1 : R)^(lowerCount I v) else 0

/-- The coefficient of J in the boundary of I in the increasing basis. -/
def boundaryCoeff (I J : Finset (Fin e)) : R := ∑ v : Fin e, coeffAt R I J v

theorem boundaryCoeff_erase (I : Finset (Fin e)) {v : Fin e} (hv : v ∈ I) :
    boundaryCoeff R I (I.erase v) = (-1 : R)^(lowerCount I v) := by
  unfold boundaryCoeff
  calc
    _ = coeffAt R I (I.erase v) v := by
      apply Finset.sum_eq_single_of_mem v (Finset.mem_univ v)
      intro w _ hw
      have hd : ¬ (w ∈ I ∧ I.erase w = I.erase v) := by
        rintro ⟨_, he⟩
        have hm : v ∈ I.erase w := Finset.mem_erase.mpr ⟨hw.symm, hv⟩
        rw [he] at hm
        simpa using hm
      simp [coeffAt, hd]
    _ = _ := by simp [coeffAt, hv]

theorem boundaryCoeff_eq_zero (I J : Finset (Fin e)) (hn : ∀ v ∈ I, I.erase v ≠ J) :
    boundaryCoeff R I J = 0 := by
  unfold boundaryCoeff
  apply Finset.sum_eq_zero
  intro v _
  have hd : ¬ (v ∈ I ∧ I.erase v = J) := fun h => hn v h.1 h.2
  simp only [coeffAt, if_neg hd]

/-- Deleting position p of the sorted face has the usual alternating coefficient. -/
theorem boundaryCoeff_orderEmbOfFin (I : Finset (Fin e)) (p : Fin I.card) :
    boundaryCoeff R I (I.erase (I.orderEmbOfFin rfl p)) = (-1 : R)^p.val := by
  rw [boundaryCoeff_erase R I (I.orderEmbOfFin_mem rfl p), lowerCount_orderEmbOfFin]

/-- The sign identity on a single genuine deletion. -/
theorem erase_sign (I : Finset (Fin e)) {v : Fin e} (hv : v ∈ I) :
    orientation R (I.erase v) * (-1 : R)^(lowerCount I v) =
      orientation R I * (-1 : R)^(lowerCount (I.erase v)ᶜ v) := by
  have hsign : (-1 : R)^v.val * (-1 : R)^(lowerCount (I.erase v)ᶜ v) =
      (-1 : R)^(lowerCount I v) := by
    rw [← lowerCount_add_compl_erase I v, pow_add, mul_assoc, sign_square, mul_one]
  rw [orientation_erase R I hv, mul_assoc, hsign]

/-- Vertexwise transpose, including the zero coefficient when the deletion fails. -/
theorem coeffAt_transpose (I J : Finset (Fin e)) (v : Fin e) :
    orientation R J * coeffAt R I J v = orientation R I * coeffAt R Jᶜ Iᶜ v := by
  by_cases hd : v ∈ I ∧ I.erase v = J
  · have hc := (deletion_compl_iff I J v).mp hd
    simp only [coeffAt, if_pos hd, if_pos hc]
    obtain ⟨hv, rfl⟩ := hd
    exact erase_sign R I hv
  · have hc := fun h => hd ((deletion_compl_iff I J v).mpr h)
    simp only [coeffAt, if_neg hd, if_neg hc, mul_zero]

/-- Signed complementation identifies the boundary with the transposed boundary
on the complementary pair. The identity applies to every choice of row and column. -/
theorem boundaryCoeff_transpose (I J : Finset (Fin e)) :
    orientation R J * boundaryCoeff R I J =
      orientation R I * boundaryCoeff R Jᶜ Iᶜ := by
  simp only [boundaryCoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => coeffAt_transpose R I J v

/-- On a deletion at v the complementary source is obtained by adjoining v to Iᶜ. -/
theorem boundaryCoeff_erase_transpose (I : Finset (Fin e)) (v : Fin e) :
    orientation R (I.erase v) * boundaryCoeff R I (I.erase v) =
      orientation R I * boundaryCoeff R (insert v Iᶜ) Iᶜ := by
  simpa only [Finset.compl_erase] using boundaryCoeff_transpose R I (I.erase v)

/-- Equivalently, recover the original entry by applying both diagonal signs. -/
theorem boundaryCoeff_eq_signed_compl (I J : Finset (Fin e)) :
    boundaryCoeff R I J = orientation R J * (orientation R I * boundaryCoeff R Jᶜ Iᶜ) := by
  rw [← boundaryCoeff_transpose R I J, ← mul_assoc, orientation_square, one_mul]

end Bresinsky.ComplementOrientation
