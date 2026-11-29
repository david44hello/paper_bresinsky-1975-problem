/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.DivisorHomology
public import Bresinsky.KoszulSimplex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finiteness and eventual vanishing of the divisor homology

Beyond the conductor plus the sum of all eight generators, the entire
simplex is present. Coning to vertex zero fills every cycle, over every
coefficient field.
-/

@[expose] public noncomputable section

namespace Bresinsky.DivisorSupport

variable (K : Type*) [Field K]

theorem finite_faceWords (m h n : ℕ) : (DivisorHomology.faceWords m h n).Finite := by
  classical
  apply DivisorHomology.cubeWord.sublists.toFinset.finite_toSet.subset
  intro s hs
  exact List.mem_toFinset.mpr (List.mem_sublists.mpr hs.1)

theorem finite_chains (m h n : ℕ) : Module.Finite K (DivisorHomology.chains K m h n) :=
  Module.Finite.span_of_finite K ((finite_faceWords m h n).image (Homology.simplex K))

private theorem finite_subquotient {V : Type*} [AddCommGroup V] [Module K V]
    (C Z B : Submodule K V) (hz : Z ≤ C) [Module.Finite K C] :
    Module.Finite K (CycleQuot K Z B) := by
  letI : FiniteDimensional K Z := FiniteDimensional.of_injective
    (K := K) (V := ↥Z) (V₂ := ↥C) (Submodule.inclusion hz) (Submodule.inclusion_injective hz)
  exact Module.Finite.of_surjective (CycleQuot.classOf K Z B) (B.submoduleOf Z).mkQ_surjective

theorem finite_homology (m h n : ℕ) :
    Module.Finite K (DivisorHomology.ReducedDivisorHomology K m h n) := by
  let C := DivisorHomology.chains K m h
  letI : Module.Finite K (C n) := finite_chains K m h n
  exact finite_subquotient K (C n) (DivisorHomology.cyclesOf K C n)
    (DivisorHomology.boundariesOf K C n) inf_le_left

theorem full_of_large_degree {m h C : ℕ} (hc : ∀ x, C ≤ x → x ∈ H8 m)
    (hh : C + (∑ i, gen m i) ≤ h) (I : Finset (Fin 8)) : Cone.DivisorFace m h I := by
  have hle : (∑ i ∈ I, gen m i) ≤ ∑ i, gen m i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  exact ⟨h - ∑ i ∈ I, gen m i, hc _ (by omega), by omega⟩

private theorem boundary_on_word (s : List ℕ) :
    Homology.boundaryWord K s = Koszul.boundary (fun _ : ℕ => (1 : K)) (Koszul.face K s) := by
  induction s with
  | nil => simp [Homology.boundaryWord]
  | cons v s ih =>
    change Homology.simplex K s - Koszul.prefix K v (Homology.boundaryWord K s) = _
    rw [ih, Koszul.boundary_cons, one_smul]
    rfl

private theorem boundary_agrees :
    Homology.boundary K = Koszul.boundary (fun _ : ℕ => (1 : K)) := by
  apply Finsupp.lhom_ext
  intro s a
  rw [Koszul.single_eq_smul_face a s]
  simp only [map_smul]
  apply congrArg (fun y : Homology.Ambient K => a • y)
  change Finsupp.linearCombination K (Homology.boundaryWord K) (Finsupp.single s 1) = _
  rw [Finsupp.linearCombination_single, one_smul, boundary_on_word]

private theorem cone_word_legal {s : List ℕ} (hs : s.Sublist DivisorHomology.cubeWord)
    (ha : 0 ∉ s) : (0::s).Sublist DivisorHomology.cubeWord := by
  change s.Sublist (0 :: [1,2,3,4,5,6,7]) at hs
  cases hs with
  | cons _ h => exact h.cons_cons 0
  | cons_cons _ _ => exact (ha (by simp)).elim

private theorem cone_mem {m h n : ℕ} (hall : ∀ I, Cone.DivisorFace m h I)
    {x : Homology.Ambient K} (hx : x ∈ DivisorHomology.chains K m h n) :
    Koszul.simplexCone K (0 : ℕ) x ∈ DivisorHomology.chains K m h (n+1) := by
  have hle : DivisorHomology.chains K m h n ≤
      (DivisorHomology.chains K m h (n+1)).comap (Koszul.simplexCone K (0 : ℕ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    change Koszul.simplexCone K (0 : ℕ) (Koszul.face K s) ∈ DivisorHomology.chains K m h (n+1)
    rw [Koszul.simplexCone_face]
    by_cases ha : 0 ∈ s
    · rw [if_pos ha]
      exact Submodule.zero_mem _
    · rw [if_neg ha]
      refine Submodule.subset_span ⟨0::s, ?_, rfl⟩
      exact ⟨cone_word_legal hs.1 ha, by simp [hs.2.1], hall _⟩
  exact hle hx

private theorem homotopy_on_chains {m h n : ℕ} {x : Homology.Ambient K}
    (hx : x ∈ DivisorHomology.chains K m h n) :
    Homology.boundary K (Koszul.simplexCone K (0 : ℕ) x) +
      Koszul.simplexCone K (0 : ℕ) (Homology.boundary K x) = x := by
  let T := (Homology.boundary K).comp (Koszul.simplexCone K (0 : ℕ)) +
    (Koszul.simplexCone K (0 : ℕ)).comp (Homology.boundary K) - LinearMap.id
  have equalOn : DivisorHomology.chains K m h n ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    have sorted : DivisorHomology.cubeWord.Pairwise (· < ·) := by decide
    change Homology.boundary K (Koszul.simplexCone K (0 : ℕ) (Koszul.face K s)) +
      Koszul.simplexCone K (0 : ℕ) (Homology.boundary K (Koszul.face K s)) - Koszul.face K s = 0
    rw [boundary_agrees]
    exact sub_eq_zero.mpr (Koszul.simplex_homotopy 0 s (sorted.sublist hs.1) (fun i _ => Nat.zero_le i))
  exact sub_eq_zero.mp (equalOn hx)

/-- All cycles in the large-degree simplex are boundaries. -/
theorem cycles_le_boundaries_of_full {m h n : ℕ} (hall : ∀ I, Cone.DivisorFace m h I) :
    DivisorHomology.cyclesOf K (DivisorHomology.chains K m h) n ≤
      DivisorHomology.boundariesOf K (DivisorHomology.chains K m h) n := by
  intro x hx
  have hz : Homology.boundary K x = 0 := hx.2
  refine ⟨Koszul.simplexCone K (0 : ℕ) x, cone_mem K hall hx.1, ?_⟩
  simpa [hz] using homotopy_on_chains K hx.1

private theorem quotient_trivial {V : Type*} [AddCommGroup V] [Module K V]
    {Z B : Submodule K V} (he : Z ≤ B) : Subsingleton (CycleQuot K Z B) := by
  have allZero (x : CycleQuot K Z B) : x = 0 := by
    obtain ⟨z, hz⟩ := (B.submoduleOf Z).mkQ_surjective x
    change CycleQuot.classOf K Z B z = x at hz
    rw [← hz]
    exact (CycleQuot.classOf_eq_zero K Z B z).mpr (he z.property)
  exact ⟨fun x y => (allZero x).trans (allZero y).symm⟩

private theorem homology_trivial_of_cycles_bound {m h n : ℕ}
    (he : DivisorHomology.cyclesOf K (DivisorHomology.chains K m h) n ≤
      DivisorHomology.boundariesOf K (DivisorHomology.chains K m h) n) :
    Subsingleton (DivisorHomology.ReducedDivisorHomology K m h n) := quotient_trivial K he

/-- At a degree beyond this bound, every divisor homology class vanishes. -/
theorem trivial_of_large_degree {m h C : ℕ} (hc : ∀ x, C ≤ x → x ∈ H8 m)
    (hh : C + (∑ i, gen m i) ≤ h) (n : ℕ) :
    Subsingleton (DivisorHomology.ReducedDivisorHomology K m h n) :=
  homology_trivial_of_cycles_bound K (cycles_le_boundaries_of_full K (full_of_large_degree hc hh))

/-- In a gap there are no divisor faces in any dimension. -/
theorem trivial_of_gap {m h : ℕ} (hh : h ∉ H8 m) (n : ℕ) :
    Subsingleton (DivisorHomology.ReducedDivisorHomology K m h n) := by
  apply homology_trivial_of_cycles_bound
  have noChains : DivisorHomology.chains K m h n ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨x, hx, he⟩ := hs.2.2
    exact (hh (he ▸ (H8 m).add_mem ((H8 m).sum_mem (fun i _ => gen_mem m i)) hx)).elim
  exact le_trans inf_le_left (noChains.trans bot_le)

/-- An oriented face in dimension at least seven would have to contain
vertex zero. Coning at zero annihilates its chain. Combined with the
ambient simplex identity this forces all cycles in these dimensions to vanish. -/
theorem trivial_of_top_degree (m h n : ℕ) (hn : 7 ≤ n) :
    Subsingleton (DivisorHomology.ReducedDivisorHomology K m h n) := by
  apply homology_trivial_of_cycles_bound
  have hat : DivisorHomology.chains K m h n ≤ LinearMap.ker (Koszul.simplexCone K (0 : ℕ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    have hv : 0 ∈ s := by
      by_contra ha
      have hlen := (cone_word_legal hs.1 ha).length_le
      change s.length + 1 ≤ 8 at hlen
      have := hs.2.1
      omega
    change Koszul.simplexCone K (0 : ℕ) (Koszul.face K s) = 0
    rw [Koszul.simplexCone_face, if_pos hv]
  intro x hx
  have hc : Koszul.simplexCone K (0 : ℕ) x = 0 := hat hx.1
  have hd : Homology.boundary K x = 0 := hx.2
  have hx0 : 0 = x := by simpa only [hc, hd, map_zero, add_zero] using homotopy_on_chains K hx.1
  rw [← hx0]
  exact Submodule.zero_mem _

end Bresinsky.DivisorSupport
