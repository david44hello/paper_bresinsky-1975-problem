/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PFForms
public import Bresinsky.TypePalette
import Bresinsky.OrderFive
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort

/-! # The normalized mixed-union bound

Each mixed degree chooses pseudo-Frobenius complements for the cross-pairs
(0,2) and (0,3). Six degrees with the same pair would give two injective
columns satisfying the five-position obstruction. The generators may have
any labeling.
-/

@[expose] public section

namespace Bresinsky.MixedQuadratic

open MixedRow (Degree chosenA chooseRow firstBlock secondBlock)
open MixedRules (SharedForms)
open StepBounds (Row)

variable {n : Fin 5 → ℕ}

private abbrev spanOf (n : Fin 5 → ℕ) := AddSubmonoid.closure (Set.range n)

/-- Extract m mixed degrees in strictly decreasing order of their chosen a.
The initial segment of the increasing enumeration of the keys is read in
reverse. Image membership recovers each key's degree in the original set. -/
theorem exists_decreasing_rows {m : ℕ} (s : Finset (Degree n)) (room : m ≤ s.card) :
    ∃ d : Fin m → Degree n, (∀ i, d i ∈ s) ∧ StrictAnti (fun i ↦ chosenA (d i)) := by
  classical
  let keys := s.image (chosenA (n := n))
  have card : keys.card = s.card :=
    Finset.card_image_of_injective s (MixedRow.chosenA_injective (n := n))
  have enough : m ≤ keys.card := by rw [card]; exact room
  let rank := keys.orderEmbOfCardLe enough
  have pre (i : Fin m) : ∃ d ∈ s, chosenA d = rank i.rev :=
    Finset.mem_image.mp (keys.orderEmbOfCardLe_mem enough i.rev)
  let d (i : Fin m) := Classical.choose (pre i)
  refine ⟨d, fun i => (Classical.choose_spec (pre i)).1, ?_⟩
  intro i j hij
  calc
    chosenA (d j) = rank j.rev := (Classical.choose_spec (pre j)).2
    _ < rank i.rev := rank.strictMono (Fin.rev_lt_rev.mpr hij)
    _ = chosenA (d i) := (Classical.choose_spec (pre i)).2.symm

private def IsColor (d : Degree n) (c : ℤ × ℤ) : Prop :=
  PFComplement (spanOf n) d.val (n 0) (n 2) c.1 ∧
  PFComplement (spanOf n) d.val (n 0) (n 3) c.2

private theorem exists_color (hc : HasConductor (spanOf n)) (d : Degree n) :
    ∃ c : ℤ × ℤ, IsColor d c := by
  let s := chooseRow d.property
  obtain ⟨fu, hu⟩ := s.pfComplement (i := 0) (j := 2) hc (by decide) (by decide)
  obtain ⟨fp, hp⟩ := s.pfComplement (i := 0) (j := 3) hc (by decide) (by decide)
  exact ⟨(fu, fp), hu, hp⟩

/-- Choose the coefficients after fixing the common PF value for this column. -/
private noncomputable def sharedColumn (rows : Fin 6 → Row n) {z t : Fin 5} {f : ℤ}
    (cols : Antitone.Columns z t)
    (cert : ∀ i, PFComplement (spanOf n) (rows i).h (n 0) (n z) f) :
    SharedForms (spanOf n) rows z t where
  f := f
  gap := (cert 0).isPF.1
  coeff := fun i => Classical.choose (pf_forward_form (rows i) cols (cert i))
  form := fun i => Classical.choose_spec (pf_forward_form (rows i) cols (cert i))

private theorem later (i : Fin 5) : ∃ k : Fin 6, i.castSucc < k :=
  ⟨Fin.last 5, i.castSucc_lt_last⟩

private theorem injective_first_five {rows : Fin 6 → Row n} {z t : Fin 5}
    (hn : ∀ v, n v ∈ spanOf n) (geo : ∀ i, Antitone.Geometry (rows i))
    (ha : StrictAnti (fun i ↦ (rows i).a)) (cols : Antitone.Columns z t)
    (c : SharedForms (spanOf n) rows z t) :
    Function.Injective (fun i : Fin 5 => (c.coeff i.castSucc).fifth) := by
  have apart {i j : Fin 5} (hij : i < j) :
      (c.coeff i.castSucc).fifth ≠ (c.coeff j.castSucc).fifth :=
    (Antitone.forward_strict hn geo ha cols c (i := i.castSucc) (j := j.castSucc)
      (Fin.castSucc_lt_castSucc_iff.mpr hij) (later j)).fifth_ne
  intro i j eq
  rcases lt_trichotomy i j with h | h | h
  · exact (apart h eq).elim
  · exact h
  · exact (apart h eq.symm).elim

private theorem six_rows_impossible {rows : Fin 6 → Row n} {fu fp : ℤ}
    (geo : ∀ i, Antitone.Geometry (rows i)) (ha : StrictAnti (fun i ↦ (rows i).a))
    (hu : ∀ i, PFComplement (spanOf n) (rows i).h (n 0) (n 2) fu)
    (hp : ∀ i, PFComplement (spanOf n) (rows i).h (n 0) (n 3) fp) : False := by
  have hn (v : Fin 5) : n v ∈ spanOf n := AddSubmonoid.subset_closure ⟨v, rfl⟩
  have pos (i : Fin 6) := (geo i).a_pos
  have uc : Antitone.Columns 2 3 := Or.inl ⟨rfl, rfl⟩
  have pc : Antitone.Columns 3 2 := Or.inr ⟨rfl, rfl⟩
  let u := sharedColumn rows uc hu
  let p := sharedColumn rows pc hp
  have antiU := Antitone.sideReversal_of_mixed_rows hn geo ha uc u
  have antiP := Antitone.sideReversal_of_mixed_rows hn geo ha pc p

  -- Restrict both rules to the first five positions in the same six-row order.
  have bwd (r i j : Fin 5) (hri : r ≤ i) (hij : i < j) :=
    MixedRules.aBwd (hn := hn) (ha := ha) (pos := pos) (u := u) (p := p)
      (antiU := antiU) (antiP := antiP) (r := r.castSucc) (i := i.castSucc) (j := j.castSucc)
      hri hij (later j)
  have fwd (i j k : Fin 5) (hij : i < j) (hjk : j < k) :=
    MixedRules.aFwd (hn := hn) (ha := ha) (pos := pos) (u := u) (p := p)
      (antiU := antiU) (antiP := antiP) (i := i.castSucc) (j := j.castSucc) (k := k.castSucc)
      hij hjk
  apply orderFive_obstruction (U := fun i : Fin 5 => (u.coeff i.castSucc).fifth)
    (P := fun i : Fin 5 => (p.coeff i.castSucc).fifth)
  · exact injective_first_five hn geo ha uc u
  · exact injective_first_five hn geo ha pc p
  · exact ⟨fun r i j hri hij => (bwd r i j hri hij).1,
      fun i j k hij hjk => (fwd i j k hij hjk).1⟩
  · exact ⟨fun r i j hri hij => (bwd r i j hri hij).2,
      fun i j k hij hjk => (fwd i j k hij hjk).2⟩

private theorem fiber_card_le (s : Finset (Degree n)) (color : Degree n → ℤ × ℤ)
    (actual : ∀ d, IsColor d (color d)) (c : ℤ × ℤ) :
    (s.filter (fun d => color d = c)).card ≤ 5 := by
  by_contra h
  obtain ⟨d, mem, dec⟩ := exists_decreasing_rows (m := 6)
    (s.filter (fun x => color x = c)) (by omega)
  let rows (i : Fin 6) := (chooseRow (d i).property).row
  have fixed (i : Fin 6) : IsColor (d i) c := by
    have eq := (Finset.mem_filter.mp (mem i)).2
    rw [← eq]
    exact actual (d i)
  exact six_rows_impossible (rows := rows) (fu := c.1) (fp := c.2)
    (fun i => (chooseRow (d i).property).geometry) dec
    (fun i => (fixed i).1) (fun i => (fixed i).2)

/-- The bound on a finite set of degrees already carrying mixed membership. -/
theorem card_degrees_le (hc : HasConductor (AddSubmonoid.closure (Set.range n)))
    (s : Finset (Degree n)) :
    s.card ≤ 5 * semigroupType (AddSubmonoid.closure (Set.range n)) ^ 2 := by
  classical
  let color (d : Degree n) := Classical.choose (exists_color hc d)
  have actual (d : Degree n) : IsColor d (color d) := Classical.choose_spec (exists_color hc d)
  have maps (d : Degree n) (_ : d ∈ s) : color d ∈ (pfPalette hc).product (pfPalette hc) :=
    Finset.mem_product.mpr ⟨(mem_pfPalette hc _).mpr (actual d).1.isPF,
      (mem_pfPalette hc _).mpr (actual d).2.isPF⟩
  simpa only [pfPalette_card] using
    (card_le_five_mul_sq_of_pair_fibers s (pfPalette hc) color maps
      (fun c _ => fiber_card_le s color actual c))

/-- Proposition U5t2 for an arbitrary labeled tuple and any finite set in
the actual normalized mixed bucket. -/
theorem mixed_union_bound (n : Fin 5 → ℕ)
    (hc : HasConductor (AddSubmonoid.closure (Set.range n))) (s : Finset ℕ)
    (hs : ∀ h ∈ s, InMixed n h firstBlock secondBlock 4) :
    s.card ≤ 5 * semigroupType (AddSubmonoid.closure (Set.range n)) ^ 2 := by
  let liftDegree : ↥s ↪ Degree n :=
    ⟨fun d => ⟨d.val, hs d.val d.property⟩,
      fun _ _ eq => Subtype.ext (congrArg (fun d : Degree n => d.val) eq)⟩
  simpa only [Finset.card_map, Finset.card_attach] using
    (card_degrees_le hc (s.attach.map liftDegree))

end Bresinsky.MixedQuadratic
