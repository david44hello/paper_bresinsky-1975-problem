/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.RelativeSimplex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Subcomplex homology ranks from the adjacent quotient differentials -/

public noncomputable section

namespace Bresinsky.ExactSubcomplexRanks

variable {K U V W X : Type*} [Field K]
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- Projecting a space containing `A` into `V ⧸ A` loses exactly the dimension of `A`. -/
private theorem finrank_project [Module.Finite K V] (A Z : Submodule K V) (hAZ : A ≤ Z) :
    Module.finrank K (Z.map A.mkQ) + Module.finrank K A = Module.finrank K Z := by
  let q := A.mkQ.domRestrict Z
  have hi : q.range = Z.map A.mkQ := LinearMap.range_domRestrict Z A.mkQ
  have hk : q.ker = A.submoduleOf Z := by
    simpa only [Submodule.ker_mkQ, Submodule.submoduleOf] using
      (LinearMap.ker_domRestrict Z A.mkQ)
  have him := congrArg (fun N : Submodule K (V ⧸ A) ↦ Module.finrank K N) hi
  have hker : Module.finrank K q.ker = Module.finrank K A :=
    (congrArg (fun N : Submodule K Z ↦ Module.finrank K N) hk).trans
      (Submodule.submoduleOfEquivOfLe hAZ).finrank_eq
  exact (congrArg₂ Nat.add him.symm hker.symm).trans q.finrank_range_add_finrank_ker

private theorem finrank_cycleQuot_add [Module.Finite K V] (Z T : Submodule K V) (hTZ : T ≤ Z) :
    Module.finrank K (CycleQuot K Z T) + Module.finrank K T = Module.finrank K Z := by
  change Module.finrank K (↥Z ⧸ T.submoduleOf Z) + Module.finrank K T = _
  rw [← (Submodule.submoduleOfEquivOfLe hTZ).finrank_eq]
  exact (T.submoduleOf Z).finrank_quotient_add_finrank

/-- Let `U → V → W → X` be exact at `V` and `W`, with subcomplex terms
`P, A, B` in `U, V, W`. The rank of the subcomplex homology at `W` plus
the ranks of the two differentials adjacent to `V ⧸ A` equals its dimension. -/
theorem finrank_subcomplex_homology_add [Module.Finite K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (k : W →ₗ[K] X)
    (P : Submodule K U) (A : Submodule K V) (B : Submodule K W)
    (hf : P ≤ A.comap f) (hg : A ≤ B.comap g) (hV : f.range = g.ker) (hW : g.range = k.ker) :
    Module.finrank K (CycleQuot K (B ⊓ k.ker) (A.map g)) +
      Module.finrank K (P.mapQ A f hf).range + Module.finrank K (A.mapQ B g hg).range =
        Module.finrank K (V ⧸ A) := by
  let Z := B.comap g
  let T := f.range ⊔ A
  have hTZ : T ≤ Z := by
    refine sup_le ?_ hg
    intro z hz
    have hzero : g z = 0 := (show z ∈ g.ker from hV ▸ hz)
    change g z ∈ B
    simpa only [hzero] using B.zero_mem
  have hin : (P.mapQ A f hf).range = T.map A.mkQ := by
    simp only [Submodule.range_mapQ, T, Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
  have hout : (A.mapQ B g hg).ker = Z.map A.mkQ := Submodule.ker_mapQ A B g hg
  have hrel : Module.finrank K (CycleQuot K Z T) =
      Module.finrank K (CycleQuot K (B ⊓ k.ker) (A.map g)) :=
    (RelativeSimplex.connectingEquiv f g k A B hV hW).finrank_eq
  have hinRank := congrArg (fun N : Submodule K (V ⧸ A) ↦ Module.finrank K N) hin
  have houtKer := congrArg (fun N : Submodule K (V ⧸ A) ↦ Module.finrank K N) hout
  have hZ := finrank_project A Z hg
  have hT := finrank_project A T (show A ≤ T from le_sup_right)
  have hH := finrank_cycleQuot_add Z T hTZ
  have hQ := (A.mapQ B g hg).finrank_range_add_finrank_ker
  omega

/-- Subtract the ranks of the genuine induced maps on the quotients in the degree above. -/
theorem finrank_subcomplex_homology [Module.Finite K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (k : W →ₗ[K] X)
    (P : Submodule K U) (A : Submodule K V) (B : Submodule K W)
    (hf : P ≤ A.comap f) (hg : A ≤ B.comap g) (hV : f.range = g.ker) (hW : g.range = k.ker) :
    Module.finrank K (CycleQuot K (B ⊓ k.ker) (A.map g)) =
      Module.finrank K (V ⧸ A) - Module.finrank K (P.mapQ A f hf).range -
        Module.finrank K (A.mapQ B g hg).range := by
  have := finrank_subcomplex_homology_add f g k P A B hf hg hV hW
  omega

/-- At the bottom of a natural-number chain complex the outgoing map on
`W` is zero. Exactness there is surjectivity of `g`, and every member of
`B` is a cycle. The quotient ranks are still taken at degree one. -/
theorem finrank_subcomplex_homology_zero [Module.Finite K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (P : Submodule K U) (A : Submodule K V) (B : Submodule K W)
    (hf : P ≤ A.comap f) (hg : A ≤ B.comap g) (hV : f.range = g.ker)
    (honto : Function.Surjective g) :
    Module.finrank K (CycleQuot K B (A.map g)) =
      Module.finrank K (V ⧸ A) - Module.finrank K (P.mapQ A f hf).range -
        Module.finrank K (A.mapQ B g hg).range := by
  have hW : g.range = (0 : W →ₗ[K] W).ker := by
    rw [LinearMap.ker_zero]
    exact LinearMap.range_eq_top.mpr honto
  have hcycles : B ⊓ (0 : W →ₗ[K] W).ker = B := by rw [LinearMap.ker_zero, inf_top_eq]
  exact (congrArg (fun Z : Submodule K W ↦ Module.finrank K (CycleQuot K Z (A.map g)))
    hcycles).symm.trans (finrank_subcomplex_homology f g (0 : W →ₗ[K] W) P A B hf hg hV hW)

end Bresinsky.ExactSubcomplexRanks
