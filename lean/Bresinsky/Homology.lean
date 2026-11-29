/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CycleQuotient
public import Mathlib.Data.List.Sublists
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The two fixed divisor-complex shapes in Theorem 1.2

The facets are written in increasing vertex order. Sublists of length `n + 1`
give the oriented basis in degree `n`. Repeated occurrences of a sublist in
different facets give the same basis vector. All degrees embed in one free
module, so kernels, images and their quotient can be taken there.

For the first union the detector is the coefficient of 14 minus that of 45.
For the second it is the coefficient of 145. In both cases the proof supplies
a filling for the difference between each cycle and the detected multiple of
the displayed generator.
-/

public section

namespace Bresinsky.Homology

noncomputable section

universe u

abbrev Word := List ℕ
abbrev Facets := List Word

@[expose] def y1Facets : Facets := [[0, 1, 5], [1, 4, 5], [0, 2, 4, 6]]

@[expose] def y2Facets : Facets :=
  [[0, 1, 5], [1, 4, 5], [0, 1, 2, 4, 6], [0, 2, 3, 4, 6],
   [0, 2, 4, 5, 6], [0, 2, 4, 6, 7]]

@[expose] def faces (F : Facets) (n : ℕ) : List Word :=
  F.flatMap (List.sublistsLen (n + 1))

theorem mem_faces_iff {F : Facets} {n : ℕ} {s : Word} :
    s ∈ faces F n ↔ ∃ f ∈ F, s.Sublist f ∧ s.length = n + 1 := by
  simp only [faces, List.mem_flatMap, List.mem_sublistsLen]

variable (K : Type u) [Field K]

abbrev Ambient := Word →₀ K

@[expose] def simplex (s : Word) : Ambient K := Finsupp.single s 1

@[expose] def extend {M : Type*} [AddCommMonoid M] [Module K M] (f : Word → M) :
    Ambient K →ₗ[K] M := Finsupp.linearCombination K f

@[local simp] private theorem extend_simplex {M : Type*} [AddCommMonoid M] [Module K M]
    (f : Word → M) (s : Word) : extend K f (simplex K s) = f s := by
  simp [extend, simplex]

@[expose] def prepend (v : ℕ) : Ambient K →ₗ[K] Ambient K :=
  extend K fun s => simplex K (v :: s)

/-- Alternating deletion, including the augmentation on one-letter words. -/
@[expose] def boundaryWord : Word → Ambient K
  | [] => 0
  | v :: s => simplex K s - prepend K v (boundaryWord s)

@[expose] def boundary : Ambient K →ₗ[K] Ambient K := extend K (boundaryWord K)

@[expose] def chains (F : Facets) (n : ℕ) : Submodule K (Ambient K) :=
  Submodule.span K (simplex K '' {s | s ∈ faces F n})

@[expose] def cycles (F : Facets) (n : ℕ) : Submodule K (Ambient K) :=
  chains K F n ⊓ LinearMap.ker (boundary K)

@[expose] def boundaries (F : Facets) (n : ℕ) : Submodule K (Ambient K) :=
  (chains K F (n + 1)).map (boundary K)

/-- Boundaries expressed in the cycle module via its inclusion. -/
abbrev boundariesInCycles (F : Facets) (n : ℕ) : Submodule K ↥(cycles K F n) :=
  (boundaries K F n).submoduleOf (cycles K F n)

/-- The cycle module modulo its boundary submodule, over the coefficient field. -/
abbrev ReducedHomology (F : Facets) (n : ℕ) : Type u :=
  CycleQuot K (V := Ambient K) (cycles K F n) (boundaries K F n)

private theorem simplex_mem {F : Facets} {n : ℕ} {s : Word}
    (h : s ∈ faces F n) : simplex K s ∈ chains K F n :=
  Submodule.subset_span ⟨s, h, rfl⟩

private theorem chains_le {F : Facets} {n : ℕ} {P : Submodule K (Ambient K)}
    (h : ∀ s ∈ faces F n, simplex K s ∈ P) : chains K F n ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private theorem boundaries_le {F : Facets} {n : ℕ} {P : Submodule K (Ambient K)}
    (h : ∀ s ∈ faces F (n + 1), boundary K (simplex K s) ∈ P) :
    boundaries K F n ≤ P := by
  rintro _ ⟨c, hc, rfl⟩
  exact chains_le K (P := P.comap (boundary K)) h hc

private def coneWord : Word → Ambient K
  | 0 :: _ => 0
  | s => simplex K (0 :: s)

private def cone : Ambient K →ₗ[K] Ambient K := extend K (coneWord K)

/-- A certificate on the basis extends linearly. On a cycle the
`cone (boundary x)` term disappears. -/
private theorem reduce_cycles {F : Facets} {n : ℕ} (w : Ambient K →ₗ[K] K)
    (z : Ambient K) (fill : Word → Ambient K)
    (h : ∀ s ∈ faces F n, fill s ∈ chains K F (n + 1) ∧
      simplex K s - cone K (boundary K (simplex K s)) - w (simplex K s) • z =
        boundary K (fill s)) (x : cycles K F n) :
    x.val - w x.val • z ∈ boundaries K F n := by
  let f : Ambient K →ₗ[K] Ambient K :=
    LinearMap.id - (cone K).comp (boundary K) - w.smulRight z
  have hle : chains K F n ≤ (boundaries K F n).comap f := by
    apply chains_le
    intro s hs
    obtain ⟨hm, he⟩ := h s hs
    exact ⟨fill s, hm, he.symm⟩
  have hx := hle x.property.1
  change x.val - cone K (boundary K x.val) - w x.val • z ∈ boundaries K F n at hx
  have hd : boundary K x.val = 0 := x.property.2
  simpa [hd] using hx

/- The next tactics split a bounded universal assertion over the actual
facet sublists. Linear identities are proved in the arbitrary coefficient
field. Closed face membership tests involve only lists of natural numbers. -/

private theorem checkCons {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ b ∈ l, P b) : ∀ b ∈ a :: l, P b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hl b hb

private theorem checkNil {α : Type*} {P : α → Prop} : ∀ b ∈ ([] : List α), P b := by
  simp

local macro "each_face" : tactic => `(tactic|
  (simp only [faces, y1Facets, y2Facets, List.flatMap_cons, List.flatMap_nil,
     List.sublistsLen_succ_cons, List.sublistsLen_succ_nil, List.sublistsLen_zero,
     List.map_cons, List.map_nil, List.cons_append, List.nil_append]
   repeat' first | exact checkNil | refine checkCons ?_ ?_))

local macro "legal_chain" : tactic => `(tactic|
  (repeat' first
    | exact simplex_mem _ (by decide)
    | exact Submodule.zero_mem _
    | apply Submodule.add_mem
    | apply Submodule.sub_mem
    | apply Submodule.neg_mem
   done))

section FaceCertificates

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def z1 : Ambient K :=
  simplex K [1, 4] - simplex K [0, 4] + simplex K [0, 1]

private def w1 : Ambient K →ₗ[K] K :=
  extend K fun s => if s = [1, 4] then 1 else if s = [4, 5] then -1 else 0

private def fill1 (s : Word) : Ambient K :=
  if s = [1, 4] then 0
  else if s = [4, 5] then simplex K [1, 4, 5] + simplex K [0, 1, 5]
  else coneWord K s

private def cycle1 : cycles K y1Facets 1 := by
  refine ⟨z1 K, ?_, ?_⟩
  · unfold z1
    legal_chain
  · change boundary K (z1 K) = 0
    simp [z1, boundary, boundaryWord, prepend] <;> abel

theorem y1_boundaries_le_cycles : boundaries K y1Facets 1 ≤ cycles K y1Facets 1 := by
  apply boundaries_le
  each_face <;>
    (constructor
     · simp [boundary, boundaryWord, prepend] <;> legal_chain
     · change boundary K (boundary K _) = 0
       simp [boundary, boundaryWord, prepend] <;> abel)

private theorem w1_cocycle : boundaries K y1Facets 1 ≤ LinearMap.ker (w1 K) := by
  apply boundaries_le
  each_face <;> change w1 K (boundary K _) = 0
  all_goals simp (config := { decide := true }) [w1, boundary, boundaryWord, prepend]

private theorem w1_cycle1 : w1 K (cycle1 K).val = 1 := by
  change w1 K (z1 K) = 1
  simp (config := { decide := true }) [w1, z1]

private theorem fill1_certificate :
    ∀ s ∈ faces y1Facets 1, fill1 K s ∈ chains K y1Facets 2 ∧
      simplex K s - cone K (boundary K (simplex K s)) - w1 K (simplex K s) • z1 K =
        boundary K (fill1 K s) := by
  each_face <;>
    (constructor
     · simp (config := { decide := true }) [fill1, coneWord] <;> legal_chain
     · simp (config := { decide := true })
         [fill1, coneWord, cone, w1, z1, boundary, boundaryWord, prepend] <;> abel)

private def z2 : Ambient K :=
  simplex K [1, 4, 5] - simplex K [0, 4, 5] + simplex K [0, 1, 5] -
    simplex K [0, 1, 4]

private def w2 : Ambient K →ₗ[K] K :=
  extend K fun s => if s = [1, 4, 5] then 1 else 0

private def fill2 (s : Word) : Ambient K :=
  if s = [1, 4, 5] then 0 else coneWord K s

private def cycle2 : cycles K y2Facets 2 := by
  refine ⟨z2 K, ?_, ?_⟩
  · unfold z2
    legal_chain
  · change boundary K (z2 K) = 0
    simp [z2, boundary, boundaryWord, prepend] <;> abel

theorem y2_boundaries_le_cycles : boundaries K y2Facets 2 ≤ cycles K y2Facets 2 := by
  apply boundaries_le
  each_face <;>
    (constructor
     · simp [boundary, boundaryWord, prepend] <;> legal_chain
     · change boundary K (boundary K _) = 0
       simp [boundary, boundaryWord, prepend] <;> abel)

private theorem w2_cocycle : boundaries K y2Facets 2 ≤ LinearMap.ker (w2 K) := by
  apply boundaries_le
  each_face <;> change w2 K (boundary K _) = 0
  all_goals simp (config := { decide := true }) [w2, boundary, boundaryWord, prepend]

private theorem w2_cycle2 : w2 K (cycle2 K).val = 1 := by
  change w2 K (z2 K) = 1
  simp (config := { decide := true }) [w2, z2]

private theorem fill2_certificate :
    ∀ s ∈ faces y2Facets 2, fill2 K s ∈ chains K y2Facets 3 ∧
      simplex K s - cone K (boundary K (simplex K s)) - w2 K (simplex K s) • z2 K =
        boundary K (fill2 K s) := by
  each_face <;>
    (constructor
     · simp (config := { decide := true }) [fill2, coneWord] <;> legal_chain
     · simp (config := { decide := true })
         [fill2, coneWord, cone, w2, z2, boundary, boundaryWord, prepend] <;> abel)

end FaceCertificates

set_option maxHeartbeats 50000

/-- The boundary of the missing triangle 014 as a homology class. -/
def y1Class : ReducedHomology K y1Facets 1 :=
  CycleQuot.classOf K (V := Ambient K) (cycles K y1Facets 1) (boundaries K y1Facets 1) (cycle1 K)

theorem y1Class_ne_zero : y1Class K ≠ 0 :=
  CycleQuot.class_ne_zero K (V := Ambient K) (cycles K y1Facets 1) (boundaries K y1Facets 1)
    (w1 K) (w1_cocycle K) (cycle1 K) (w1_cycle1 K)

/-- Reduced first homology of the union of 015, 145 and 0246. -/
def y1_reducedH1_equiv : ReducedHomology K y1Facets 1 ≃ₗ[K] K :=
  CycleQuot.equivOfDetector K (V := Ambient K) (cycles K y1Facets 1) (boundaries K y1Facets 1)
    (w1 K) (w1_cocycle K) (cycle1 K) (w1_cycle1 K)
    (reduce_cycles K (F := y1Facets) (n := 1) (w1 K) (z1 K) (fill1 K) (fill1_certificate K))

/-- The boundary of the missing tetrahedron 0145 as a homology class. -/
def y2Class : ReducedHomology K y2Facets 2 :=
  CycleQuot.classOf K (V := Ambient K) (cycles K y2Facets 2) (boundaries K y2Facets 2) (cycle2 K)

theorem y2Class_ne_zero : y2Class K ≠ 0 :=
  CycleQuot.class_ne_zero K (V := Ambient K) (cycles K y2Facets 2) (boundaries K y2Facets 2)
    (w2 K) (w2_cocycle K) (cycle2 K) (w2_cycle2 K)

/-- Reduced second homology of the six-facet union in the proof for y₂. -/
def y2_reducedH2_equiv : ReducedHomology K y2Facets 2 ≃ₗ[K] K :=
  CycleQuot.equivOfDetector K (V := Ambient K) (cycles K y2Facets 2) (boundaries K y2Facets 2)
    (w2 K) (w2_cocycle K) (cycle2 K) (w2_cycle2 K)
    (reduce_cycles K (F := y2Facets) (n := 2) (w2 K) (z2 K) (fill2 K) (fill2_certificate K))

end

end Bresinsky.Homology
