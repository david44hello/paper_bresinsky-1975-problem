/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedSymmetric
public import Bresinsky.BucketPartition
import Bresinsky.MixedFour
import Bresinsky.Reindex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! # Proposition U4 for mixed degrees of arbitrary type

Color each degree by a pseudo-Frobenius complement for each of the four
cross-pairs. A fiber of size five supplies five rows to the common-column
obstruction. The type enters only through the size of the palette.
-/

@[expose] public section

namespace Bresinsky.MixedQuartic

open MixedRow (Degree chooseRow firstBlock secondBlock)
open MixedFour (PFEntry FourColors palette4)

variable {n : Fin 5 → ℕ}

private abbrev generated (n : Fin 5 → ℕ) := AddSubmonoid.closure (Set.range n)

private structure Certificates (d : Degree n) (c : FourColors (generated n)) : Prop where
  u : PFComplement (generated n) d.val (n 0) (n 2) c.1.1.val
  p : PFComplement (generated n) d.val (n 0) (n 3) c.1.2.val
  q : PFComplement (generated n) d.val (n 1) (n 2) c.2.1.val
  v : PFComplement (generated n) d.val (n 1) (n 3) c.2.2.val

private theorem exists_color (hc : HasConductor (generated n)) (d : Degree n) :
    ∃ c : FourColors (generated n), Certificates d c := by
  let s := chooseRow d.property
  obtain ⟨fu, hu⟩ := s.pfComplement (i := 0) (j := 2) hc (by decide) (by decide)
  obtain ⟨fp, hp⟩ := s.pfComplement (i := 0) (j := 3) hc (by decide) (by decide)
  obtain ⟨fq, hq⟩ := s.pfComplement (i := 1) (j := 2) hc (by decide) (by decide)
  obtain ⟨fv, hv⟩ := s.pfComplement (i := 1) (j := 3) hc (by decide) (by decide)
  let c : FourColors (generated n) :=
    ((⟨fu, hu.isPF⟩, ⟨fp, hp.isPF⟩), (⟨fq, hq.isPF⟩, ⟨fv, hv.isPF⟩))
  exact ⟨c, ⟨hu, hp, hq, hv⟩⟩

private theorem fiber_card_le (s : Finset (Degree n))
    (color : Degree n → FourColors (generated n)) (actual : ∀ d, Certificates d (color d))
    (c : FourColors (generated n)) : (s.filter (fun d => color d = c)).card ≤ 4 := by
  by_contra h
  obtain ⟨d, mem, dec⟩ := MixedQuadratic.exists_decreasing_rows (m := 5)
    (s.filter (fun x => color x = c)) (by omega)
  have fixed (i : Fin 5) : Certificates (d i) c := by
    rw [← (Finset.mem_filter.mp (mem i)).2]
    exact actual (d i)
  exact MixedSymmetric.five_shared_complements d dec
    (fu := c.1.1.val) (fp := c.1.2.val) (fq := c.2.1.val) (fv := c.2.2.val)
    (fun i => (fixed i).u) (fun i => (fixed i).p)
    (fun i => (fixed i).q) (fun i => (fixed i).v)

/-- Bound for a finite set carrying normalized mixed membership in its elements. -/
theorem card_degrees_le (hc : HasConductor (AddSubmonoid.closure (Set.range n)))
    (s : Finset (Degree n)) :
    s.card ≤ 4 * semigroupType (AddSubmonoid.closure (Set.range n)) ^ 4 := by
  classical
  let color (d : Degree n) := Classical.choose (exists_color hc d)
  have actual (d : Degree n) : Certificates d (color d) := Classical.choose_spec (exists_color hc d)

  -- Attach the PF proofs to the integer palette so palette4 can use its entries.
  let entry : ↥(pfPalette hc) ↪ PFEntry (generated n) :=
    ⟨fun x => ⟨x.val, (mem_pfPalette hc x.val).mp x.property⟩,
      fun _ _ e => Subtype.ext (congrArg (fun f : PFEntry (generated n) => f.val) e)⟩
  let palette := (pfPalette hc).attach.map entry
  have allMem (f : PFEntry (generated n)) : f ∈ palette := by
    let x : ↥(pfPalette hc) := ⟨f.val, (mem_pfPalette hc f.val).mpr f.property⟩
    exact Finset.mem_map.mpr ⟨x, Finset.mem_attach _ x, Subtype.ext rfl⟩
  have maps (d : Degree n) (_ : d ∈ s) : color d ∈ palette4 palette := by
    change color d ∈ (palette.product palette).product (palette.product palette)
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨allMem _, allMem _⟩,
      Finset.mem_product.mpr ⟨allMem _, allMem _⟩⟩
  calc
    s.card ≤ 4 * (palette4 palette).card :=
      Finset.card_le_mul_card_image_of_maps_to (f := color) maps 4
        (fun c _ => fiber_card_le s color actual c)
    _ = 4 * semigroupType (AddSubmonoid.closure (Set.range n)) ^ 4 := by
      simp only [MixedFour.palette4, Finset.product_eq_sprod, Finset.card_product, palette,
        Finset.card_map, Finset.card_attach, pfPalette_card]
      ring

/-- The actual mixed union for the first two and next two generator labels. -/
theorem mixed_union_bound (n : Fin 5 → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range n))) (s : Finset ℕ)
    (hs : ∀ h ∈ s, InMixed n h firstBlock secondBlock 4) :
    s.card ≤ 4 * semigroupType (AddSubmonoid.closure (Set.range n)) ^ 4 := by
  let liftDegree : ↥s ↪ Degree n :=
    ⟨fun d => ⟨d.val, hs d.val d.property⟩,
      fun _ _ e => Subtype.ext (congrArg (fun d : Degree n => d.val) e)⟩
  simpa only [Finset.card_map, Finset.card_attach] using
    (card_degrees_le hc (s.attach.map liftDegree))

/-- Proposition U4 for any valid pair of blocks and its omitted generator. -/
theorem mixed_union_bound_all_partitions (n : Fin 5 → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range n))) (s : Finset ℕ)
    {A B : Partitions.Block} {o : Fin 5} (valid : ValidBlockPair A B o)
    (hs : ∀ h ∈ s, InMixed n h A B o) :
    s.card ≤ 4 * semigroupType (AddSubmonoid.closure (Set.range n)) ^ 4 := by
  obtain ⟨hA, hB, hd, hoA, hoB⟩ := valid
  let σ := Reindex.blockPermutation hA hB hd hoA hoB
  have hc' := (Reindex.hasConductor_comp n σ).mpr hc
  have hmix : ∀ h ∈ s, InMixed (n ∘ σ) h firstBlock secondBlock 4 := fun h hh =>
    (Reindex.canonical_inMixed_iff n hA hB hd hoA hoB h).mpr (hs h hh)
  simpa only [Reindex.semigroupType_comp] using mixed_union_bound (n ∘ σ) hc' s hmix

end Bresinsky.MixedQuartic
