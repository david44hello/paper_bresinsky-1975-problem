/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Cone
public import Bresinsky.Homology
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reduced homology of the parameterized cube divisor complexes

The oriented simplices are the increasing words whose vertex sets divide the
specified degree in the monoid `H8 m`. The fixed facets describe their chain
spaces at the two witness families, in every chain degree.

The bridge from divisor homology to the multigraded Tor groups of the
semigroup ring remains open.
-/

@[expose] public section

namespace Bresinsky.DivisorHomology

def cubeWord : Homology.Word := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Recover the cube vertices occurring in an oriented word. -/
def vertexSet (s : Homology.Word) : Finset (Fin 8) :=
  Finset.univ.filter (fun i : Fin 8 => i.val ∈ s)

/-- A basis word in chain degree n uses n+1 distinct vertices in increasing order. -/
def faceWords (m h n : ℕ) : Set Homology.Word :=
  {s | s.Sublist cubeWord ∧ s.length = n + 1 ∧ Cone.DivisorFace m h (vertexSet s)}

section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

-- Both tests are closed, bounded assertions about the 256 oriented cube words.
private theorem y1_facet_test : ∀ s ∈ cubeWord.sublists,
    (vertexSet s ⊆ Cone.evenVertices ∨ Cone.TriangleFace (vertexSet s)) ↔
      ∃ f ∈ Homology.y1Facets, s.Sublist f := by
  decide +kernel

private theorem y2_facet_test : ∀ s ∈ cubeWord.sublists,
    (Cone.ExtendedEvenFace (vertexSet s) ∨ Cone.TriangleFace (vertexSet s)) ↔
      ∃ f ∈ Homology.y2Facets, s.Sublist f := by
  decide +kernel

end

private theorem faceWords_eq_of_facets (m h n : ℕ) (F : Homology.Facets)
    (hground : ∀ f ∈ F, f.Sublist cubeWord)
    (hfaces : ∀ s ∈ cubeWord.sublists, Cone.DivisorFace m h (vertexSet s) ↔
      ∃ f ∈ F, s.Sublist f) :
    faceWords m h n = {s | s ∈ Homology.faces F n} := by
  apply Set.ext
  intro s
  change (s.Sublist cubeWord ∧ s.length = n + 1 ∧ Cone.DivisorFace m h (vertexSet s)) ↔
    s ∈ Homology.faces F n
  rw [Homology.mem_faces_iff]
  constructor
  · rintro ⟨hg, hn, hd⟩
    obtain ⟨f, hf, hsf⟩ := (hfaces s (List.mem_sublists.mpr hg)).mp hd
    exact ⟨f, hf, hsf, hn⟩
  · rintro ⟨f, hf, hsf, hn⟩
    have hg := hsf.trans (hground f hf)
    exact ⟨hg, hn, (hfaces s (List.mem_sublists.mpr hg)).mpr ⟨f, hf, hsf⟩⟩

theorem y1_faceWords_eq (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) (n : ℕ) :
    faceWords m (Fibers.y1 m k) n = {s | s ∈ Homology.faces Homology.y1Facets n} := by
  apply faceWords_eq_of_facets
  · decide +kernel
  · intro s hs
    exact (Cone.y1_divisorFace_iff m k hm hk hkm (vertexSet s)).trans (y1_facet_test s hs)

theorem y2_faceWords_eq (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) (n : ℕ) :
    faceWords m (Fibers.y2 m k) n = {s | s ∈ Homology.faces Homology.y2Facets n} := by
  apply faceWords_eq_of_facets
  · decide +kernel
  · intro s hs
    exact (Cone.y2_divisorFace_iff m k hm hk hkm (vertexSet s)).trans (y2_facet_test s hs)

noncomputable section

universe u
variable (K : Type u) [Field K]

/-- Chains on the squarefree divisors of h, in the ambient oriented-word module. -/
def chains (m h n : ℕ) : Submodule K (Homology.Ambient K) :=
  Submodule.span K (Homology.simplex K '' faceWords m h n)

theorem y1_chains_eq (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    chains K m (Fibers.y1 m k) = Homology.chains K Homology.y1Facets := by
  funext n
  exact congrArg (fun S : Set Homology.Word => Submodule.span K (Homology.simplex K '' S))
    (y1_faceWords_eq m k hm hk hkm n)

theorem y2_chains_eq (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) :
    chains K m (Fibers.y2 m k) = Homology.chains K Homology.y2Facets := by
  funext n
  exact congrArg (fun S : Set Homology.Word => Submodule.span K (Homology.simplex K '' S))
    (y2_faceWords_eq m k hm hk hkm n)

/-- The alternating deletion boundary includes augmentation on one-letter words. -/
abbrev cyclesOf (C : ℕ → Submodule K (Homology.Ambient K)) (n : ℕ) :
    Submodule K (Homology.Ambient K) :=
  C n ⊓ LinearMap.ker (Homology.boundary K)

abbrev boundariesOf (C : ℕ → Submodule K (Homology.Ambient K)) (n : ℕ) :
    Submodule K (Homology.Ambient K) :=
  (C (n + 1)).map (Homology.boundary K)

theorem y1_boundaries_le_cycles (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    boundariesOf K (chains K m (Fibers.y1 m k)) 1 ≤ cyclesOf K (chains K m (Fibers.y1 m k)) 1 := by
  rw [y1_chains_eq K m k hm hk hkm]
  exact Homology.y1_boundaries_le_cycles K

theorem y2_boundaries_le_cycles (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) :
    boundariesOf K (chains K m (Fibers.y2 m k)) 2 ≤ cyclesOf K (chains K m (Fibers.y2 m k)) 2 := by
  rw [y2_chains_eq K m k hm hk hkm]
  exact Homology.y2_boundaries_le_cycles K

set_option maxHeartbeats 50000

/-- Cycles modulo the boundary submodule expressed in the cycle module. -/
abbrev CycleQuotient (C : ℕ → Submodule K (Homology.Ambient K)) (n : ℕ) : Type u :=
  Bresinsky.CycleQuot K (cyclesOf K C n) (boundariesOf K C n)

abbrev ReducedDivisorHomology (m h n : ℕ) : Type u :=
  CycleQuotient K (chains K m h) n

def equivOfChainsEq {C : ℕ → Submodule K (Homology.Ambient K)} {F : Homology.Facets}
    (hC : C = Homology.chains K F) (n : ℕ) :
    CycleQuotient K C n ≃ₗ[K] Homology.ReducedHomology K F n := by
  subst C
  exact LinearEquiv.refl K (Homology.ReducedHomology K F n)

/-- Reduced first homology at the actual divisor degree y₁(m,k). -/
def y1_reducedH1_equiv (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    ReducedDivisorHomology K m (Fibers.y1 m k) 1 ≃ₗ[K] K :=
  (equivOfChainsEq K (y1_chains_eq K m k hm hk hkm) 1).trans (Homology.y1_reducedH1_equiv K)

/-- Reduced second homology at the actual divisor degree y₂(m,k). -/
def y2_reducedH2_equiv (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) :
    ReducedDivisorHomology K m (Fibers.y2 m k) 2 ≃ₗ[K] K :=
  (equivOfChainsEq K (y2_chains_eq K m k hm hk hkm) 2).trans (Homology.y2_reducedH2_equiv K)

theorem y1_finrank (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    Module.finrank K (ReducedDivisorHomology K m (Fibers.y1 m k) 1) = 1 :=
  (y1_reducedH1_equiv K m k hm hk hkm).finrank_eq.trans (CommSemiring.finrank_self K)

theorem y2_finrank (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k < m) :
    Module.finrank K (ReducedDivisorHomology K m (Fibers.y2 m k) 2) = 1 :=
  (y2_reducedH2_equiv K m k hm hk hkm).finrank_eq.trans (CommSemiring.finrank_self K)

end

end Bresinsky.DivisorHomology
