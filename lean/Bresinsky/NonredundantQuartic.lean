/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.BothSideRows
public import Bresinsky.BucketPartition
public import Bresinsky.TypePalette
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! # Proposition M3 at arbitrary type

Each nonredundant degree is assigned its two minimizing block representatives
and one full factorization for each of its four PF complements. The two row
orders use the same factorizations. An ordered PF quadruple occurs at most
three times.
-/

@[expose] public section

namespace Bresinsky.NonredundantQuartic

open BothSideRows (spanOf Minima Witness blockSwap FormColumns)
open MixedRow (firstBlock secondBlock)
open StepBounds (Row)

variable {n : Fin 5 → ℕ} {h : ℕ}

/-- Positive representations on a block with the least possible first coordinate. -/
def MinimumPair (x y h : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1 * x + p.2 * y = h ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a * x + b * y = h → p.1 ≤ a

theorem minimumPair_iff (s : MixedRow.Selected n h) (hy : 0 < n 1) (p : ℕ × ℕ) :
    MinimumPair (n 0) (n 1) h p ↔ p = (s.row.a, s.row.b) := by
  have he : s.row.a * n 0 + s.row.b * n 1 = h := by exact_mod_cast s.row.left_eq.symm
  have ha := s.geometry.a_pos
  have hb := s.geometry.b_pos
  constructor
  · rintro ⟨hp, hq, hdeg, hmin⟩
    have ea : p.1 = s.row.a := Nat.le_antisymm (hmin _ _ ha hb he) (s.minimal _ _ hp hq hdeg)
    have eb : p.2 * n 1 = s.row.b * n 1 := by
      rw [ea] at hdeg
      exact Nat.add_left_cancel (hdeg.trans he.symm)
    exact Prod.ext ea (Nat.eq_of_mul_eq_mul_right hy eb)
  · rintro rfl
    exact ⟨ha, hb, he, s.minimal⟩

/-- For positive generator weights each block has one ordered minimizing pair. -/
theorem minima_unique (m : Minima n h) (hn : ∀ i, 0 < n i) :
    (∃! p, MinimumPair (n 0) (n 1) h p) ∧ (∃! p, MinimumPair (n 2) (n 3) h p) := by
  have uniq {g : Fin 5 → ℕ} (s : MixedRow.Selected g h) (hy : 0 < g 1) :
      ∃! p, MinimumPair (g 0) (g 1) h p :=
    ⟨_, (minimumPair_iff s hy _).mpr rfl, fun p hp ↦ (minimumPair_iff s hy p).mp hp⟩
  exact ⟨uniq m.aSelected (hn 1), uniq m.bSelected (hn 3)⟩

/-- Ordered as ((u,p),(q,v)), using the two first-block indices as rows. -/
abbrev Color := (ℤ × ℤ) × (ℤ × ℤ)

def Color.transpose (c : Color) : Color := ((c.1.1, c.2.1), (c.1.2, c.2.2))

def IsPFColor (S : AddSubmonoid ℕ) (c : Color) : Prop :=
  IsPseudoFrobenius S c.1.1 ∧ IsPseudoFrobenius S c.1.2 ∧
    IsPseudoFrobenius S c.2.1 ∧ IsPseudoFrobenius S c.2.2

theorem IsPFColor.transpose {S : AddSubmonoid ℕ} {c : Color} (hc : IsPFColor S c) :
    IsPFColor S (Color.transpose c) := ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2⟩

structure Entry (n : Fin 5 → ℕ) (h : ℕ) (i j : Fin 5) where
  f : ℤ
  cert : PFComplement (spanOf n) h (n i) (n j) f
  vector : Witness n h f i j

noncomputable def chooseEntry (hc : HasConductor (spanOf n)) (m : Minima n h)
    {i j : Fin 5} (hi : i ∈ firstBlock) (hj : j ∈ secondBlock) : Entry n h i j := by
  let ex := m.aSelected.pfComplement hc hi hj
  let f := Classical.choose ex
  have cert : PFComplement (spanOf n) h (n i) (n j) f := Classical.choose_spec ex
  let ew := pfComplement_coefficients n cert
  exact ⟨f, cert, ⟨Classical.choose ew, (Classical.choose_spec ew).1,
    (Classical.choose_spec ew).2.1, (Classical.choose_spec ew).2.2⟩⟩

structure Data (n : Fin 5 → ℕ) (h : ℕ) where
  minima : Minima n h
  u : Entry n h 0 2
  p : Entry n h 0 3
  q : Entry n h 1 2
  v : Entry n h 1 3

abbrev Degree (n : Fin 5 → ℕ) := {h : ℕ // Nonredundant n h firstBlock secondBlock 4}

noncomputable def prepare (hc : HasConductor (spanOf n)) (x : Degree n) : Data n x.val :=
  let m := BothSideRows.chooseMinima x.property
  { minima := m
    u := chooseEntry hc m (by decide) (by decide)
    p := chooseEntry hc m (by decide) (by decide)
    q := chooseEntry hc m (by decide) (by decide)
    v := chooseEntry hc m (by decide) (by decide) }

def Data.color (s : Data n h) : Color := ((s.u.f, s.p.f), (s.q.f, s.v.f))

theorem Data.isPFColor (s : Data n h) : IsPFColor (spanOf n) s.color :=
  ⟨s.u.cert.isPF, s.p.cert.isPF, s.q.cert.isPF, s.v.cert.isPF⟩

/-- Fixing a color retains every coefficient of each chosen complement. -/
structure Vectors (n : Fin 5 → ℕ) (h : ℕ) (c : Color) where
  u : Witness n h c.1.1 0 2
  p : Witness n h c.1.2 0 3
  q : Witness n h c.2.1 1 2
  v : Witness n h c.2.2 1 3

def Data.vectors (s : Data n h) : Vectors n h s.color :=
  ⟨s.u.vector, s.p.vector, s.q.vector, s.v.vector⟩

def Vectors.exchange {c : Color} (w : Vectors n h c) :
    Vectors (n ∘ blockSwap) h (Color.transpose c) :=
  ⟨w.u.exchange, w.q.exchange, w.p.exchange, w.v.exchange⟩

theorem Vectors.exchange_fifths {c : Color} (w : Vectors n h c) :
    w.exchange.u.w 4 = w.u.w 4 ∧ w.exchange.p.w 4 = w.q.w 4 ∧
    w.exchange.q.w 4 = w.p.w 4 ∧ w.exchange.v.w 4 = w.v.w 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

def columns {ι : Type*} {S : AddSubmonoid ℕ} {c : Color} (hc : IsPFColor S c)
    (r : ι → Row n) (w : ∀ i, Vectors n (r i).h c) : FormColumns S r where
  u := BothSideRows.forwardColumn hc.1.1 r (Or.inl ⟨rfl, rfl⟩) (fun i ↦ (w i).u)
  p := BothSideRows.forwardColumn hc.2.1.1 r (Or.inr ⟨rfl, rfl⟩) (fun i ↦ (w i).p)
  q := BothSideRows.reverseColumn hc.2.2.1.1 r (Or.inl ⟨rfl, rfl⟩) (fun i ↦ (w i).q)
  v := BothSideRows.reverseColumn hc.2.2.2.1 r (Or.inr ⟨rfl, rfl⟩) (fun i ↦ (w i).v)

/-- Sort each side by its own minima. Both orders use the original row labels
and the same four fifth coordinates; exchanging the blocks transposes the PF labels. -/
theorem four_same_color_impossible {c : Color} (hc : IsPFColor (spanOf n) c)
    {d : Fin 4 → ℕ} (hd : Function.Injective d) (m : ∀ i, Minima n (d i))
    (w : ∀ i, Vectors n (d i) c) : False := by
  let sa (i : Fin 4) := (m i).aSelected
  let sb (i : Fin 4) := (m i).bSelected
  obtain ⟨a, ha, hb⟩ := BothSideRows.selected_order sa hd
  obtain ⟨b, ha', hb'⟩ := BothSideRows.selected_order sb hd
  have hn (i : Fin 5) : n i ∈ spanOf n := AddSubmonoid.subset_closure ⟨i, rfl⟩
  have hn' (i : Fin 5) : (n ∘ blockSwap) i ∈ spanOf n := hn (blockSwap i)
  let ca := columns hc (fun i ↦ (sa i).row) w
  let cb := columns (IsPFColor.transpose hc) (fun i ↦ (sb i).row) (fun i ↦ (w i).exchange)
  have ar := BothSideRows.rules_in_order hn sa ca a ha hb
  have br := BothSideRows.rules_in_order hn' sb cb b ha' hb'
  exact BothSides.fourRow_obstruction ar br

/-- No fourth distinct degree can lie in a fiber of the chosen ordered color. -/
theorem color_fiber_card_le_three (s : Finset (Degree n)) (data : ∀ x : Degree n, Data n x.val)
    (c : Color) : (s.filter (fun x ↦ (data x).color = c)).card ≤ 3 := by
  classical
  let T := s.filter (fun x ↦ (data x).color = c)
  change T.card ≤ 3
  by_contra hbig
  have room : 4 ≤ T.card := by omega
  let pick := T.orderEmbOfCardLe room
  let d (i : Fin 4) := (pick i).val
  have hd : Function.Injective d := fun _ _ he ↦ pick.injective (Subtype.ext he)
  have fixed (i : Fin 4) : (data (pick i)).color = c :=
    (Finset.mem_filter.mp (T.orderEmbOfCardLe_mem room i)).2
  have pf : IsPFColor (spanOf n) c := (fixed 0) ▸ (data (pick 0)).isPFColor
  exact four_same_color_impossible pf hd (fun i ↦ (data (pick i)).minima)
    (fun i ↦ (fixed i) ▸ (data (pick i)).vectors)

/-- The palette has four independently ordered PF slots, with repetition allowed. -/
theorem card_degrees_le (hc : HasConductor (spanOf n)) (s : Finset (Degree n)) :
    s.card ≤ 3 * semigroupType (spanOf n) ^ 4 := by
  classical
  let data := prepare hc
  let color (x : Degree n) := (data x).color
  let P := pfPalette hc
  let colors := (P.product P).product (P.product P)
  have maps (x : Degree n) (_ : x ∈ s) : color x ∈ colors := by
    have hp := (data x).isPFColor
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_pfPalette hc _).mpr hp.1, (mem_pfPalette hc _).mpr hp.2.1⟩,
      Finset.mem_product.mpr ⟨(mem_pfPalette hc _).mpr hp.2.2.1, (mem_pfPalette hc _).mpr hp.2.2.2⟩⟩
  calc
    s.card ≤ 3 * colors.card := Finset.card_le_mul_card_image_of_maps_to (f := color) maps 3
      (fun c _ ↦ color_fiber_card_le_three s data c)
    _ = 3 * semigroupType (spanOf n) ^ 4 := by
      simp only [colors, P, Finset.product_eq_sprod, Finset.card_product, pfPalette_card]
      ring

theorem normalized_bound (hc : HasConductor (spanOf n)) (D : Finset ℕ)
    (hm : ∀ h ∈ D, Nonredundant n h firstBlock secondBlock 4) :
    D.card ≤ 3 * semigroupType (spanOf n) ^ 4 := by
  let liftDegree : ↥D ↪ Degree n :=
    ⟨fun x ↦ ⟨x.val, hm x.val x.property⟩,
      fun _ _ he ↦ Subtype.ext (congrArg (fun z : Degree n ↦ z.val) he)⟩
  simpa only [Finset.card_map, Finset.card_attach] using card_degrees_le hc (D.attach.map liftDegree)

theorem bound_all_partitions (hc : HasConductor (spanOf n)) (D : Finset ℕ)
    {A B : Partitions.Block} {o : Fin 5} (hv : ValidBlockPair A B o)
    (hm : ∀ h ∈ D, Nonredundant n h A B o) : D.card ≤ 3 * semigroupType (spanOf n) ^ 4 := by
  obtain ⟨hA, hB, hd, hoa, hob⟩ := hv
  let σ := Reindex.blockPermutation hA hB hd hoa hob
  obtain ⟨ha, hb, ho⟩ := Reindex.blockPermutation_spec hA hB hd hoa hob
  have hc' := (Reindex.hasConductor_comp n σ).mpr hc
  have hm' (h : ℕ) (hh : h ∈ D) : Nonredundant (n ∘ σ) h firstBlock secondBlock 4 := by
    apply (Reindex.nonredundant_iff n h σ firstBlock secondBlock 4).mpr
    simpa only [σ, firstBlock, secondBlock, ha, hb, ho] using hm h hh
  simpa only [spanOf, Reindex.semigroupType_comp] using normalized_bound hc' D hm'

theorem nonredDegrees_card_le (hc : HasConductor (spanOf n)) (D : Finset ℕ)
    {A B : Partitions.Block} {o : Fin 5} (hv : ValidBlockPair A B o) :
    (nonredDegrees n D A B o).card ≤ 3 * semigroupType (spanOf n) ^ 4 :=
  bound_all_partitions hc _ hv (fun _ hh ↦ (mem_nonredDegrees.mp hh).2)

/-- Proposition M3 for the full set of nonredundant degrees of a valid block pair. -/
theorem proposition_M3 (hc : HasConductor (spanOf n))
    {A B : Partitions.Block} {o : Fin 5} (hv : ValidBlockPair A B o) :
    {h : ℕ | Nonredundant n h A B o}.ncard ≤ 3 * semigroupType (spanOf n) ^ 4 := by
  classical
  have hf : {h : ℕ | Nonredundant n h A B o}.Finite := by
    apply (finite_disconnected_degrees n hc).subset
    intro k hk
    obtain ⟨x, y, _, _, sep⟩ := (show Nonredundant n k A B o from hk).1
    exact fun conn ↦ sep (conn x y)
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact bound_all_partitions hc hf.toFinset hv (fun _ hh ↦ hf.mem_toFinset.mp hh)

end Bresinsky.NonredundantQuartic
