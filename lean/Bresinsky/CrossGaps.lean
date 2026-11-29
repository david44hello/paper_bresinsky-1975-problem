/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedSupports
public import Bresinsky.BettiSupport

/-! # From separated components to pseudo-Frobenius complements -/

@[expose] public section

namespace Bresinsky

private theorem weightedDegree_unit {e : ℕ} (g : Fin e → ℕ) (i : Fin e) :
    weightedDegree g (Pi.single i 1) = g i := by
  classical
  simp [weightedDegree, Pi.single_apply, ite_mul]

private theorem signed_mem_iff_rep {e : ℕ} (g : Fin e → ℕ) (z : ℤ) :
    IntMem (AddSubmonoid.closure (Set.range g)) z ↔ ∃ x, (weightedDegree g x : ℤ) = z := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx⟩ := (mem_closure_iff_weightedDegree g).mp hk
    exact ⟨x, congrArg Nat.cast hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (mem_closure_iff_weightedDegree g).mpr ⟨x, rfl⟩, rfl⟩

theorem residual_mem_of_support {e h : ℕ} {g : Fin e → ℕ} (x : FactorFiber g h)
    {i : Fin e} (hi : i ∈ factorSupport x.val) :
    IntMem (AddSubmonoid.closure (Set.range g)) ((h : ℤ) - g i) := by
  classical
  have hpos := (mem_factorSupport ..).mp hi
  let t := x.val - Pi.single i 1
  have hsum : t + Pi.single i 1 = x.val := by
    funext j
    apply Nat.sub_add_cancel
    by_cases heq : j = i
    · subst j
      simp only [Pi.single_eq_same]
      omega
    · simp [Pi.single_apply, heq, Ne.symm heq]
  have hd := congrArg (weightedDegree g) hsum
  rw [weightedDegree_add, weightedDegree_unit, x.property] at hd
  exact (signed_mem_iff_rep ..).mpr ⟨t, by omega⟩

theorem cross_residual_gap {e h : ℕ} {g : Fin e → ℕ} {x y : FactorFiber g h}
    (hsep : ¬ (presentationFiberGraph g ∅ h).Reachable x y) {i j : Fin e}
    (hi : i ∈ factorSupport x.val) (hj : j ∈ factorSupport y.val) :
    ¬ IntMem (AddSubmonoid.closure (Set.range g)) ((h : ℤ) - g i - g j) := by
  classical
  intro hmem
  obtain ⟨v, hv⟩ := (signed_mem_iff_rep ..).mp hmem
  let w := v + Pi.single i 1 + Pi.single j 1
  have wh : weightedDegree g w = h := by
    dsimp [w]
    rw [weightedDegree_add, weightedDegree_add, weightedDegree_unit, weightedDegree_unit]
    omega
  let z : FactorFiber g h := ⟨w, wh⟩
  have hzi : i ∈ factorSupport z.val := by
    apply (mem_factorSupport ..).mpr
    change 0 < w i
    simp only [w, Pi.add_apply, Pi.single_eq_same]
    omega
  have hzj : j ∈ factorSupport z.val := by
    apply (mem_factorSupport ..).mpr
    change 0 < w j
    simp only [w, Pi.add_apply, Pi.single_eq_same]
    omega
  exact hsep ((reachable_of_shared_index hi hzi).trans (reachable_of_shared_index hzj hj))

/-- Every cross-pair in an actual mixed bucket supplies one of the
paper's complements. Both block orientations are allowed. -/
theorem mixed_pfComplement {e h : ℕ} {g : Fin e → ℕ} {A B : Finset (Fin e)}
    {o i j : Fin e} (hc : HasConductor (AddSubmonoid.closure (Set.range g)))
    (hm : InMixed g h A B o) (hi : i ∈ A) (hj : j ∈ B) :
    ∃ f : ℤ, PFComplement (AddSubmonoid.closure (Set.range g)) h (g i) (g j) f := by
  have core {x y : FactorFiber g h} (hsep : ¬ (presentationFiberGraph g ∅ h).Reachable x y)
      (hxi : i ∈ factorSupport x.val) (hyj : j ∈ factorSupport y.val) :
      ∃ f : ℤ, PFComplement (AddSubmonoid.closure (Set.range g)) h (g i) (g j) f :=
    exists_pfComplement hc (residual_mem_of_support x hxi) (residual_mem_of_support y hyj)
      (cross_residual_gap hsep hxi hyj)
  rcases hm with ⟨⟨x, y, hx, hy, hs⟩, _, _⟩ | ⟨x, y, hx, hy, hs⟩
  · exact core hs (by rwa [hx]) (by rwa [hy])
  · exact core hs (by rwa [hx]) (by rw [hy]; exact Finset.mem_insert_of_mem hj)

end Bresinsky
