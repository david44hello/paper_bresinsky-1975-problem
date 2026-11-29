/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedSupports
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

/-! # Relabeling generator coordinates in a mixed bucket

The permutation sends new indices to old indices. Thus reindexing a tuple
composes it with the permutation, and its support moves by the inverse.
-/

@[expose] public section

namespace Bresinsky.Reindex

variable {e : ℕ}

theorem weightedDegree_comp (n x : Fin e → ℕ) (σ : Equiv.Perm (Fin e)) :
    weightedDegree (n ∘ σ) (x ∘ σ) = weightedDegree n x :=
  Equiv.sum_comp σ (fun i ↦ x i * n i)

theorem range_comp (n : Fin e → ℕ) (σ : Equiv.Perm (Fin e)) :
    Set.range (n ∘ σ) = Set.range n := by
  ext k
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ.symm i, congrArg n (σ.apply_symm_apply i)⟩

theorem closure_range_comp (n : Fin e → ℕ) (σ : Equiv.Perm (Fin e)) :
    AddSubmonoid.closure (Set.range (n ∘ σ)) = AddSubmonoid.closure (Set.range n) :=
  congrArg AddSubmonoid.closure (range_comp n σ)

theorem hasConductor_comp (n : Fin e → ℕ) (σ : Equiv.Perm (Fin e)) :
    HasConductor (AddSubmonoid.closure (Set.range (n ∘ σ))) ↔
      HasConductor (AddSubmonoid.closure (Set.range n)) := by rw [closure_range_comp]

theorem semigroupType_comp (n : Fin e → ℕ) (σ : Equiv.Perm (Fin e)) :
    semigroupType (AddSubmonoid.closure (Set.range (n ∘ σ))) =
      semigroupType (AddSubmonoid.closure (Set.range n)) := by rw [closure_range_comp]

def fiberEquiv (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e)) :
    FactorFiber n h ≃ FactorFiber (n ∘ σ) h where
  toFun x := ⟨x.val ∘ σ, (weightedDegree_comp n x.val σ).trans x.property⟩
  invFun y := ⟨y.val ∘ σ.symm, by
    have he : (n ∘ σ) ∘ σ.symm = n := funext fun i ↦ congrArg n (σ.apply_symm_apply i)
    simpa only [he] using (weightedDegree_comp (n ∘ σ) y.val σ.symm).trans y.property⟩
  left_inv x := Subtype.ext (funext fun i ↦ congrArg x.val (σ.apply_symm_apply i))
  right_inv y := Subtype.ext (funext fun i ↦ congrArg y.val (σ.symm_apply_apply i))

private theorem adj_empty_iff {n : Fin e → ℕ} {h : ℕ} (x y : FactorFiber n h) :
    (presentationFiberGraph n ∅ h).Adj x y ↔
      x ≠ y ∧ ∃ i, 0 < x.val i ∧ 0 < y.val i := by
  simp [presentationFiberGraph]

def fiberGraphIso (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e)) :
    presentationFiberGraph n ∅ h ≃g presentationFiberGraph (n ∘ σ) ∅ h where
  toEquiv := fiberEquiv n h σ
  map_rel_iff' := by
    intro x y
    let E := fiberEquiv n h σ
    change (presentationFiberGraph (n ∘ σ) ∅ h).Adj (E x) (E y) ↔
      (presentationFiberGraph n ∅ h).Adj x y
    simp only [adj_empty_iff]
    constructor
    · rintro ⟨hne, i, hx, hy⟩
      exact ⟨fun he ↦ hne (congrArg E he), σ i, hx, hy⟩
    · rintro ⟨hne, i, hx, hy⟩
      refine ⟨fun he ↦ hne (E.injective he), σ.symm i, ?_⟩
      change 0 < x.val (σ (σ.symm i)) ∧ 0 < y.val (σ (σ.symm i))
      simpa only [σ.apply_symm_apply] using And.intro hx hy

theorem reachable_iff (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e))
    (x y : FactorFiber n h) :
    (presentationFiberGraph (n ∘ σ) ∅ h).Reachable (fiberEquiv n h σ x) (fiberEquiv n h σ y) ↔
      (presentationFiberGraph n ∅ h).Reachable x y :=
  SimpleGraph.Iso.reachable_iff (φ := fiberGraphIso n h σ)

theorem preconnected_iff (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e)) :
    (presentationFiberGraph (n ∘ σ) ∅ h).Preconnected ↔ (presentationFiberGraph n ∅ h).Preconnected :=
  (fiberGraphIso n h σ).preconnected_iff.symm

theorem factorSupport_comp (x : Fin e → ℕ) (σ : Equiv.Perm (Fin e)) :
    factorSupport (x ∘ σ) = (factorSupport x).map σ.symm.toEmbedding := by
  ext i
  simp only [mem_factorSupport, Finset.mem_map_equiv, Equiv.symm_symm, Function.comp_apply]

theorem support_eq_iff (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e))
    (x : FactorFiber n h) (A : Finset (Fin e)) :
    factorSupport (fiberEquiv n h σ x).val = A ↔ factorSupport x.val = A.map σ.toEmbedding := by
  change factorSupport (x.val ∘ σ) = A ↔ _
  rw [factorSupport_comp]
  exact σ.finsetCongr.symm_apply_eq

theorem opposed_iff (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e)) (A B : Finset (Fin e)) :
    Opposed (n ∘ σ) h A B ↔ Opposed n h (A.map σ.toEmbedding) (B.map σ.toEmbedding) := by
  let E := fiberEquiv n h σ
  constructor
  · rintro ⟨u, v, hu, hv, hsep⟩
    obtain ⟨x, rfl⟩ := E.surjective u
    obtain ⟨y, rfl⟩ := E.surjective v
    exact ⟨x, y, (support_eq_iff n h σ x A).mp hu, (support_eq_iff n h σ y B).mp hv,
      fun hr ↦ hsep ((reachable_iff n h σ x y).mpr hr)⟩
  · rintro ⟨x, y, hx, hy, hsep⟩
    exact ⟨E x, E y, (support_eq_iff n h σ x A).mpr hx, (support_eq_iff n h σ y B).mpr hy,
      fun hr ↦ hsep ((reachable_iff n h σ x y).mp hr)⟩

theorem nonredundant_iff (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e))
    (A B : Finset (Fin e)) (o : Fin e) :
    Nonredundant (n ∘ σ) h A B o ↔
      Nonredundant n h (A.map σ.toEmbedding) (B.map σ.toEmbedding) (σ o) := by
  simp only [Nonredundant, opposed_iff n h σ, Finset.map_insert, Equiv.toEmbedding_apply]

theorem inMixed_iff (n : Fin e → ℕ) (h : ℕ) (σ : Equiv.Perm (Fin e))
    (A B : Finset (Fin e)) (o : Fin e) :
    InMixed (n ∘ σ) h A B o ↔ InMixed n h (A.map σ.toEmbedding) (B.map σ.toEmbedding) (σ o) := by
  simp only [InMixed, nonredundant_iff n h σ, opposed_iff n h σ, Finset.map_insert,
    Equiv.toEmbedding_apply]

section Five

variable {A B : Finset (Fin 5)} {o : Fin 5}

theorem existsUnique_omitted (hA : A.card = 2) (hB : B.card = 2) (hAB : Disjoint A B) :
    ∃! o : Fin 5, o ∉ A ∧ o ∉ B := by
  have hc : ((A ∪ B)ᶜ).card = 1 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hAB, hA, hB, Fintype.card_fin]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have omitted (j : Fin 5) : (j ∉ A ∧ j ∉ B) ↔ j = i := by
    calc
      (j ∉ A ∧ j ∉ B) ↔ j ∈ (A ∪ B)ᶜ := by simp
      _ ↔ j = i := by simp only [hi, Finset.mem_singleton]
  exact ⟨i, (omitted i).mpr rfl, fun j hj ↦ (omitted j).mp hj⟩

private theorem sorted_pair {T : Finset (Fin 5)} (hT : T.card = 2) :
    {T.orderEmbOfFin hT 0, T.orderEmbOfFin hT 1} = T := by
  have hne : T.orderEmbOfFin hT 0 ≠ T.orderEmbOfFin hT 1 :=
    (T.orderEmbOfFin hT).injective.ne (by decide)
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset (T.orderEmbOfFin_mem hT 0)
      (Finset.singleton_subset_iff.mpr (T.orderEmbOfFin_mem hT 1))
  · simp [hT, hne]

/-- List both blocks in increasing order and put the omitted index last. -/
def blockOrder (hA : A.card = 2) (hB : B.card = 2) (o : Fin 5) : Fin 5 → Fin 5 :=
  ![A.orderEmbOfFin hA 0, A.orderEmbOfFin hA 1, B.orderEmbOfFin hB 0, B.orderEmbOfFin hB 1, o]

noncomputable def blockPermutation (hA : A.card = 2) (hB : B.card = 2) (hAB : Disjoint A B)
    (hoA : o ∉ A) (hoB : o ∉ B) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (blockOrder hA hB o) ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨by
    intro j
    by_cases hjA : j ∈ A
    · have hj : j ∈ ({A.orderEmbOfFin hA 0, A.orderEmbOfFin hA 1} : Finset (Fin 5)) := by
        rw [sorted_pair hA]
        exact hjA
      rcases Finset.mem_insert.mp hj with he | he
      · exact ⟨0, he.symm⟩
      · exact ⟨1, (Finset.mem_singleton.mp he).symm⟩
    by_cases hjB : j ∈ B
    · have hj : j ∈ ({B.orderEmbOfFin hB 0, B.orderEmbOfFin hB 1} : Finset (Fin 5)) := by
        rw [sorted_pair hB]
        exact hjB
      rcases Finset.mem_insert.mp hj with he | he
      · exact ⟨2, he.symm⟩
      · exact ⟨3, (Finset.mem_singleton.mp he).symm⟩
    exact ⟨4, (existsUnique_omitted hA hB hAB).unique ⟨hoA, hoB⟩ ⟨hjA, hjB⟩⟩, rfl⟩)

theorem blockPermutation_spec (hA : A.card = 2) (hB : B.card = 2) (hAB : Disjoint A B)
    (hoA : o ∉ A) (hoB : o ∉ B) :
    let σ := blockPermutation hA hB hAB hoA hoB
    ({0, 1} : Finset (Fin 5)).map σ.toEmbedding = A ∧
      ({2, 3} : Finset (Fin 5)).map σ.toEmbedding = B ∧ σ 4 = o := by
  dsimp only
  refine ⟨?_, ?_, rfl⟩
  · rw [Finset.map_insert, Finset.map_singleton]
    exact sorted_pair hA
  · rw [Finset.map_insert, Finset.map_singleton]
    exact sorted_pair hB

/-- The same permutation identifies all mixed degrees simultaneously. -/
theorem canonical_inMixed_iff (n : Fin 5 → ℕ) (hA : A.card = 2) (hB : B.card = 2)
    (hAB : Disjoint A B) (hoA : o ∉ A) (hoB : o ∉ B) (h : ℕ) :
    InMixed (n ∘ blockPermutation hA hB hAB hoA hoB) h {0, 1} {2, 3} 4 ↔
      InMixed n h A B o := by
  obtain ⟨ha, hb, ho⟩ := blockPermutation_spec hA hB hAB hoA hoB
  rw [inMixed_iff, ha, hb, ho]

theorem canonical_mixed_degrees (n : Fin 5 → ℕ) (hA : A.card = 2) (hB : B.card = 2)
    (hAB : Disjoint A B) (hoA : o ∉ A) (hoB : o ∉ B) :
    {h : ℕ | InMixed (n ∘ blockPermutation hA hB hAB hoA hoB) h {0, 1} {2, 3} 4} =
      {h : ℕ | InMixed n h A B o} :=
  Set.ext (canonical_inMixed_iff n hA hB hAB hoA hoB)

/-- Apply a local bound to the very same finite collection of degree values. -/
theorem mixed_card_le_of_canonical (n : Fin 5 → ℕ) (hA : A.card = 2) (hB : B.card = 2)
    (hAB : Disjoint A B) (hoA : o ∉ A) (hoB : o ∉ B) (D : Finset ℕ) (b : ℕ)
    (localBound : (∀ h ∈ D, InMixed (n ∘ blockPermutation hA hB hAB hoA hoB) h {0, 1} {2, 3} 4) →
      D.card ≤ b)
    (hD : ∀ h ∈ D, InMixed n h A B o) : D.card ≤ b :=
  localBound fun h hh ↦ (canonical_inMixed_iff n hA hB hAB hoA hoB h).mpr (hD h hh)

end Five

end Bresinsky.Reindex
