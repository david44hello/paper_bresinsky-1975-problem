/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.DivisorGluing
public import Bresinsky.GeneralWeightSupport
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Reflection of homogeneous Koszul weights for symmetric semigroups

Sum the homogeneous ranks on the interval from zero to F plus the sum of
the generator weights. Reflection reverses that interval, including both
endpoints. A missing face in one fiber corresponds to its complementary
present face in the reflected fiber.
-/

public noncomputable section

namespace Bresinsky.WeightReflection

open GeneralWeightSupport ActualWeightSpace

variable {e : ℕ} (g : Fin e → ℕ)

def cutoff (F : ℤ) : ℕ := (F+1).toNat + ∑ i, g i

theorem conductor {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F) {x : ℕ}
    (hx : (F+1).toNat ≤ x) : x ∈ MonomialBasis.degrees g := by
  by_contra h
  have hgap : ¬ IntMem (MonomialBasis.degrees g) (x : ℤ) := by
    rintro ⟨a, ha, he⟩
    exact h ((show a = x by exact_mod_cast he) ▸ ha)
  have hle := hs.greatest_gap.2 hgap
  omega

theorem admissible_iff_signed (h : ℕ) (I : Finset (Fin e)) :
    Admissible g h I ↔ SignedDivisorFace (MonomialBasis.degrees g) g h I := by
  have eqSum := Nat.cast_sum (R := ℤ) I g
  constructor
  · rintro ⟨hle, hmem⟩
    exact ⟨h - ∑ i ∈ I, g i, hmem, by rw [Nat.cast_sub hle, eqSum]⟩
  · rintro ⟨a, ha, he⟩
    rw [← eqSum] at he
    exact ⟨by omega, (show a = h - ∑ i ∈ I, g i by omega) ▸ ha⟩

private theorem cutoff_cast {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F) :
    (cutoff g F : ℤ) = (F+1) + ∑ i, (g i : ℤ) := by
  have gap : ¬ IntMem (MonomialBasis.degrees g) (-1) := by rintro ⟨a, _, he⟩; omega
  have hlow := hs.greatest_gap.2 gap
  unfold cutoff
  rw [Nat.cast_add, Int.toNat_of_nonneg (by omega), Nat.cast_sum]

theorem admissible_reflection {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F)
    {h : ℕ} (hh : h < cutoff g F) (I : Finset (Fin e)) :
    Admissible g h I ↔ ¬ Admissible g (cutoff g F - 1 - h) Iᶜ := by
  have hc := cutoff_cast g hs
  have href : ((cutoff g F - 1 - h : ℕ) : ℤ) = F + (∑ i, (g i : ℤ)) - h := by omega
  rw [admissible_iff_signed, admissible_iff_signed, href]
  exact DivisorGluing.complement_face_iff g hs h I

/-- Missing subsets of cardinality k, paired with present subsets of
cardinality e-k in the reflected homogeneous term. -/
def missingEquiv {F : ℤ} (hs : SymmetricAt (MonomialBasis.degrees g) F)
    {h : ℕ} (hh : h < cutoff g F) (k : ℕ) (hk : k ≤ e) :
    {I : Finset (Fin e) // I.card = k ∧ ¬ Admissible g h I} ≃
      ↥(legalFaces g (e-k) (cutoff g F - 1 - h)) where
  toFun I := ⟨I.valᶜ, (mem_legalFaces g).mpr ⟨by simp [Finset.card_compl, I.property.1],
    Classical.byContradiction (fun hn => I.property.2 ((admissible_reflection g hs hh _).mpr hn))⟩⟩
  invFun J := by
    obtain ⟨hj, had⟩ := (mem_legalFaces g).mp J.property
    refine ⟨J.valᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hj]
      omega
    · intro hJ
      exact ((admissible_reflection g hs hh _).mp hJ) (by simpa using had)
  left_inv _ := Subtype.ext (compl_compl _)
  right_inv _ := Subtype.ext (compl_compl _)

/-- Local reflected rank equality implies self-duality of the actual
total ranks, using the proved projector decomposition in each degree. -/
theorem total_of_reflected_ranks (K : Type*) [Field K] {F : ℤ}
    (hs : SymmetricAt (MonomialBasis.degrees g) F) (he : 0 < e) (n : ℕ)
    (localEq : ∀ h < cutoff g F, Module.finrank K (actualWeightSpace K g n h) =
      Module.finrank K (actualWeightSpace K g (e-1-n) (cutoff g F-1-h))) :
    TorRanks.bettiNumber K g n = TorRanks.bettiNumber K g (e-1-n) := by
  have sumRank (i : ℕ) : TorRanks.bettiNumber K g i =
      ∑ h ∈ Finset.range (cutoff g F), Module.finrank K (actualWeightSpace K g i h) :=
    (finite_and_bettiNumber_eq_sum g K he (fun _ hx => conductor g hs hx) i).2
  rw [sumRank n, sumRank (e-1-n)]
  refine (Finset.sum_congr rfl (fun h hh => localEq h (Finset.mem_range.mp hh))).trans ?_
  exact Finset.sum_range_reflect (fun h => Module.finrank K (actualWeightSpace K g (e-1-n) h))
    (cutoff g F)

end Bresinsky.WeightReflection
