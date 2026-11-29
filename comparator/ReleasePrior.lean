/-
Bresinsky's problem (1975) is false. Statements for the focused paper.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Bresinsky.Family
public import Bresinsky.FinitePresentation
public import Bresinsky.Cone
public import Bresinsky.Homology
public import Bresinsky.TorRanks
public import Bresinsky.FiveStatements
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Bresinsky

universe u

theorem focused_theorem_1_1 {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ({x : ℕ | x ∉ H8 m}.Finite ∧ (atoms (H8 m)).ncard = 8) ∧
    (SymmetricAt (H8 m) (cubeF m) ∧ IsGreatest {z : ℤ | ¬ IntMem (H8 m) z} (cubeF m : ℤ) ∧
      semigroupType (H8 m) = 1) ∧
    m-1 ≤ presentationNumber (gen m) ∧
    ({x : ℕ | x ∉ gluedFamily m r}.Finite ∧ (atoms (gluedFamily m r)).ncard = 8+r ∧
      SymmetricAt (gluedFamily m r) (familyFrobenius m r) ∧ semigroupType (gluedFamily m r) = 1) ∧
    presentationNumber (gluedGen m r) = presentationNumber (gen m)+r ∧
    m-1+r ≤ presentationNumber (gluedGen m r) := by
  sorry

theorem symmetric_presentation_unbounded {e : ℕ} (he : 8 ≤ e) (B : ℕ) :
    ∃ (S : AddSubmonoid ℕ) (g : Fin e → ℕ) (F : ℤ),
      {x : ℕ | x ∉ S}.Finite ∧ Function.Injective g ∧
      AddSubmonoid.closure (Set.range g) = S ∧ atoms S = Set.range g ∧
      (atoms S).ncard = e ∧ SymmetricAt S F ∧ B < presentationNumber g := by
  sorry

namespace DivisorHomology

def cubeWord : Homology.Word := [0, 1, 2, 3, 4, 5, 6, 7]

def vertexSet (s : Homology.Word) : Finset (Fin 8) :=
  Finset.univ.filter (fun i : Fin 8 => i.val ∈ s)

def faceWords (m h n : ℕ) : Set Homology.Word :=
  {s | s.Sublist cubeWord ∧ s.length = n + 1 ∧ Cone.DivisorFace m h (vertexSet s)}

noncomputable section

variable (K : Type u) [Field K]

def chains (m h n : ℕ) : Submodule K (Homology.Ambient K) :=
  Submodule.span K (Homology.simplex K '' faceWords m h n)

abbrev cyclesOf (C : ℕ → Submodule K (Homology.Ambient K)) (n : ℕ) :
    Submodule K (Homology.Ambient K) :=
  C n ⊓ LinearMap.ker (Homology.boundary K)

abbrev boundariesOf (C : ℕ → Submodule K (Homology.Ambient K)) (n : ℕ) :
    Submodule K (Homology.Ambient K) :=
  (C (n + 1)).map (Homology.boundary K)

abbrev CycleQuotient (C : ℕ → Submodule K (Homology.Ambient K)) (n : ℕ) : Type u :=
  Bresinsky.CycleQuot K (cyclesOf K C n) (boundariesOf K C n)

abbrev ReducedDivisorHomology (m h n : ℕ) : Type u :=
  CycleQuotient K (chains K m h) n

theorem y1_finrank (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    Module.finrank K (ReducedDivisorHomology K m (Fibers.y1 m k) 1) = 1 := by
  sorry

theorem y2_finrank (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) :
    Module.finrank K (ReducedDivisorHomology K m (Fibers.y2 m k) 2) = 1 := by
  sorry

end

end DivisorHomology

namespace BettiLower

theorem b2_lower (K : Type u) [Field K] (m : ℕ) (_hm : 2 ≤ m)
    (hBrunsHerzog :
      ∃ β : ℕ →₀ ℕ,
        (∀ h ∈ H8 m, β h = Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h 1)) ∧
        (∀ h ∉ H8 m, β h = 0) ∧
        TorRanks.bettiNumber K (gen m) 2 = β.sum (fun _ multiplicity => multiplicity)) :
    m - 2 ≤ TorRanks.bettiNumber K (gen m) 2 := by
  sorry

theorem b3_lower (K : Type u) [Field K] (m : ℕ) (_hm : 2 ≤ m)
    (hBrunsHerzog :
      ∃ β : ℕ →₀ ℕ,
        (∀ h ∈ H8 m, β h = Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h 2)) ∧
        (∀ h ∉ H8 m, β h = 0) ∧
        TorRanks.bettiNumber K (gen m) 3 = β.sum (fun _ multiplicity => multiplicity)) :
    m - 3 ≤ TorRanks.bettiNumber K (gen m) 3 := by
  sorry

end BettiLower

open TorRanks (bettiNumber)

abbrev BrunsHerzogMultiplicity (K : Type u) [Field K] (m j : ℕ) : Prop :=
  ∃ β : ℕ →₀ ℕ,
    (∀ h ∈ H8 m, β h = Module.finrank K (DivisorHomology.ReducedDivisorHomology K m h j)) ∧
    (∀ h ∉ H8 m, β h = 0) ∧
    bettiNumber K (gen m) (j + 1) = β.sum (fun _ multiplicity => multiplicity)

structure BaseBettiBounds (K : Type u) [Field K] (m : ℕ) : Prop where
  left : bettiNumber K (gen m) 0 = 1
  right : bettiNumber K (gen m) 7 = 1
  dual : ∀ i : ℕ, i < 8 → bettiNumber K (gen m) i = bettiNumber K (gen m) (7 - i)
  first : m - 1 ≤ bettiNumber K (gen m) 1
  second : m - 2 ≤ bettiNumber K (gen m) 2
  third : m - 3 ≤ bettiNumber K (gen m) 3
  interior : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → m - 3 ≤ bettiNumber K (gen m) i

noncomputable def extendedBetti (K : Type u) [Field K] {e : ℕ} (g : Fin e → ℕ) (i : ℤ) : ℕ :=
  if i < 0 then 0 else TorRanks.bettiNumber K g i.toNat

def SingleGluingBettiInput (K : Type u) [Field K] (m : ℕ) : Prop :=
  ∀ r : ℕ,
    let g := gluedGen m r
    let S := gluedFamily m r
    let d := gluingFactor m r
    Function.Injective g → Set.range g = atoms S → {x : ℕ | x ∉ S}.Finite → Odd d →
    (∃ x ∈ S, ∃ y ∈ S, 0 < x ∧ 0 < y ∧ d = x + y) →
    ∀ i : ℕ, TorRanks.bettiNumber K (gluedGen m (r+1)) i =
      ∑ j ∈ Finset.range (i+1), TorRanks.bettiNumber K g j *
        ((if j = i then 1 else 0) + (if j + 1 = i then 1 else 0))

theorem glued_betti_convolution (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m)
    (hGS : SingleGluingBettiInput K m) (r : ℕ) (i : ℤ) :
    extendedBetti K (gluedGen m r) i =
      ∑ j ∈ Finset.range (r+1), r.choose j * extendedBetti K (gen m) (i-(j : ℤ)) := by
  sorry

structure FamilyBettiInputs (K : Type u) [Field K] (m : ℕ) : Prop where
  hZero : bettiNumber K (gen m) 0 = 1
  hFirst : bettiNumber K (gen m) 1 = presentationNumber (gen m)
  hTail : ∀ i : ℕ, 8 ≤ i → bettiNumber K (gen m) i = 0
  hDual : SymmetricAt (H8 m) (cubeF m) → ∀ i : ℕ, i < 8 →
    bettiNumber K (gen m) i = bettiNumber K (gen m) (7-i)
  hBH1 : BrunsHerzogMultiplicity K m 1
  hBH2 : BrunsHerzogMultiplicity K m 2
  hGS : SingleGluingBettiInput K m

theorem focused_theorem_1_2 (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m)
    (H : FamilyBettiInputs K m) (r : ℕ) :
    BaseBettiBounds K m ∧
    (∀ i : ℕ, bettiNumber K (gluedGen m r) i =
      ∑ j ∈ Finset.range (r+1), r.choose j * extendedBetti K (gen m) ((i : ℤ)-j)) ∧
    bettiNumber K (gluedGen m r) 0 = 1 ∧
    bettiNumber K (gluedGen m r) (r+7) = 1 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ r+6 → m-3 ≤ bettiNumber K (gluedGen m r) i) := by
  sorry

theorem all_interior_betti_diverge (K : Type u) [Field K] (e : ℕ) (he : 8 ≤ e)
    (H : ∀ m : ℕ, 2 ≤ m → FamilyBettiInputs K m) :
    ∀ threshold : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ i : ℕ, 1 ≤ i → i ≤ e-2 →
        threshold < bettiNumber K (gluedGen m (e-8)) i := by
  sorry

theorem focused_theorem_1_3 {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} (hs : FiveSystem S g) :
    presentationNumber g ≤ 5 + 75 * semigroupType S ^ 2 := by
  sorry

theorem focused_corollary_1_4_almost {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hF : IsGreatest {z : ℤ | ¬ IntMem S z} F)
    (ha : AlmostSymmetricAt S F)
    (hMoscariello : {n : ℕ | n ∉ S}.Finite → (atoms S).ncard = 5 →
      IsGreatest {z : ℤ | ¬ IntMem S z} F → AlmostSymmetricAt S F →
      {f : ℤ | IsPseudoFrobenius S f}.ncard ≤ 473) :
    presentationNumber g ≤ 16779680 := by
  sorry

theorem focused_corollary_1_4_family {ι : Type*} (S : ι → AddSubmonoid ℕ)
    (g : ι → Fin 5 → ℕ) (hg : ∀ i, FiveSystem (S i) (g i)) (T : ℕ)
    (ht : ∀ i, semigroupType (S i) ≤ T) : ∀ i, presentationNumber (g i) ≤ 5 + 75 * T ^ 2 := by
  sorry

theorem focused_theorem_1_5_presentation {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {F : ℤ}
    (hg : FiveSystem S g) (hs : SymmetricAt S F) : presentationNumber g ≤ 60 := by
  sorry

theorem focused_theorem_1_5_betti (K : Type*) [Field K] {S : AddSubmonoid ℕ}
    {g : Fin 5 → ℕ} {F : ℤ} (hg : FiveSystem S g) (hs : SymmetricAt S F)
    (hZero : TorRanks.bettiNumber K g 0 = 1)
    (hFirst : TorRanks.bettiNumber K g 1 = presentationNumber g)
    (hDual : SymmetricAt S F → ∀ i : ℕ, i < 5 →
      TorRanks.bettiNumber K g i = TorRanks.bettiNumber K g (5-1-i))
    (hEuler : (∑ i ∈ Finset.range 5, (-1 : ℤ)^i * (TorRanks.bettiNumber K g i : ℤ)) = 0) :
    TorRanks.bettiNumber K g 0 = 1 ∧ TorRanks.bettiNumber K g 1 = presentationNumber g ∧
    TorRanks.bettiNumber K g 2 = 2 * presentationNumber g - 2 ∧
    TorRanks.bettiNumber K g 3 = presentationNumber g ∧ TorRanks.bettiNumber K g 4 = 1 ∧
    TorRanks.bettiNumber K g 1 ≤ 60 ∧ TorRanks.bettiNumber K g 3 ≤ 60 ∧
    TorRanks.bettiNumber K g 2 ≤ 118 := by
  sorry

end Bresinsky
