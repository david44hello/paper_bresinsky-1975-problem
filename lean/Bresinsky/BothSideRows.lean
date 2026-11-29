/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.PFForms
public import Bresinsky.Reindex
public import Bresinsky.CrossRules
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Two minimal block factorizations and shared complement vectors for M3 -/

@[expose] public section

namespace Bresinsky.BothSideRows

open MixedRow (firstBlock secondBlock Selected)
open MixedRules (Coeff aForm SharedForms)
open StepBounds (Row)

abbrev spanOf (n : Fin 5 → ℕ) := AddSubmonoid.closure (Set.range n)

abbrev exchangeIndex : Fin 5 → Fin 5 := ![2, 3, 0, 1, 4]

theorem exchange_twice (i : Fin 5) : exchangeIndex (exchangeIndex i) = i := by
  fin_cases i <;> rfl

/-- Exchange the two ordered blocks, fixing the fifth generator. -/
def blockSwap : Equiv.Perm (Fin 5) where
  toFun := exchangeIndex
  invFun := exchangeIndex
  left_inv := exchange_twice
  right_inv := exchange_twice

@[simp] theorem first_map : firstBlock.map blockSwap.toEmbedding = secondBlock := by
  rw [Finset.map_insert, Finset.map_singleton] <;> rfl

@[simp] theorem second_map : secondBlock.map blockSwap.toEmbedding = firstBlock := by
  rw [Finset.map_insert, Finset.map_singleton] <;> rfl

variable {n : Fin 5 → ℕ} {h : ℕ} {F : ℤ}

private theorem opposed_flip {A B : Finset (Fin 5)} (hop : Opposed n h A B) : Opposed n h B A := by
  obtain ⟨x, y, hx, hy, hsep⟩ := hop
  exact ⟨y, x, hy, hx, fun hr ↦ hsep hr.symm⟩

theorem nonredundant_swap (hn : Nonredundant n h firstBlock secondBlock 4) :
    Nonredundant (n ∘ blockSwap) h firstBlock secondBlock 4 := by
  apply (Reindex.nonredundant_iff n h blockSwap firstBlock secondBlock 4).mpr
  rw [first_map, second_map]
  exact ⟨opposed_flip hn.1, hn.2.2, hn.2.1⟩

/-- Both points are in the original fiber. Each first coefficient is minimized
over all positive two-generator representations on its own block. -/
structure Minima (n : Fin 5 → ℕ) (h : ℕ) where
  nonredundant : Nonredundant n h firstBlock secondBlock 4
  left : FactorFiber n h
  right : FactorFiber n h
  left_support : factorSupport left.val = firstBlock
  right_support : factorSupport right.val = secondBlock
  separated : ¬ (presentationFiberGraph n ∅ h).Reachable left right
  minA : ∀ a b : ℕ, 0 < a → 0 < b → a * n 0 + b * n 1 = h → left.val 0 ≤ a
  minC : ∀ c d : ℕ, 0 < c → 0 < d → c * n 2 + d * n 3 = h → right.val 2 ≤ c

noncomputable def chooseMinima (hn : Nonredundant n h firstBlock secondBlock 4) : Minima n h := by
  let E := Reindex.fiberEquiv n h blockSwap
  let a : Selected n h := MixedRow.chooseRow (Or.inl hn)
  let b : Selected (n ∘ blockSwap) h := MixedRow.chooseRow (Or.inl (nonredundant_swap hn))
  let y := E.symm b.left
  have hy : factorSupport y.val = secondBlock := by
    have hs : factorSupport (E y).val = firstBlock := by
      simpa only [y, E.apply_symm_apply] using b.left_support
    simpa only [first_map] using (Reindex.support_eq_iff n h blockSwap y firstBlock).mp hs
  refine ⟨hn, a.left, y, a.left_support, hy, ?_, a.minimal, b.minimal⟩
  obtain ⟨u, v, hu, hv, hsep⟩ := hn.1
  have hl : (presentationFiberGraph n ∅ h).Reachable u a.left :=
    reachable_of_shared_index (i := 0) (by rw [hu]; decide) (by rw [a.left_support]; decide)
  have hr : (presentationFiberGraph n ∅ h).Reachable y v :=
    reachable_of_shared_index (i := 2) (by rw [hy]; decide) (by rw [hv]; decide)
  exact fun path ↦ hsep ((hl.trans path).trans hr)

def Minima.aSelected (m : Minima n h) : Selected n h where
  left := m.left
  right := m.right
  left_support := m.left_support
  right_case := Or.inl ⟨m.nonredundant, m.right_support⟩
  separated := m.separated
  minimal := m.minA

/-- Read exactly the same two points in the opposite order. -/
def Minima.bSelected (m : Minima n h) : Selected (n ∘ blockSwap) h where
  left := Reindex.fiberEquiv n h blockSwap m.right
  right := Reindex.fiberEquiv n h blockSwap m.left
  left_support := (Reindex.support_eq_iff n h blockSwap m.right firstBlock).mpr
    (by simpa only [first_map] using m.right_support)
  right_case := Or.inl ⟨nonredundant_swap m.nonredundant,
    (Reindex.support_eq_iff n h blockSwap m.left secondBlock).mpr
      (by simpa only [second_map] using m.left_support)⟩
  separated := fun hr ↦ m.separated ((Reindex.reachable_iff n h blockSwap m.right m.left).mp hr).symm
  minimal := m.minC

theorem Minima.row_coordinates (m : Minima n h) :
    m.bSelected.row.a = m.aSelected.row.c ∧ m.bSelected.row.b = m.aSelected.row.d ∧
    m.bSelected.row.c = m.aSelected.row.a ∧ m.bSelected.row.d = m.aSelected.row.b :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Minima.row_fifths_zero (m : Minima n h) :
    m.aSelected.row.e = 0 ∧ m.bSelected.row.e = 0 := by
  have hr : 4 ∉ factorSupport m.right.val := by rw [m.right_support]; decide
  have hl : 4 ∉ factorSupport m.left.val := by rw [m.left_support]; decide
  change m.right.val 4 = 0 ∧ m.left.val 4 = 0
  rw [mem_factorSupport] at hr hl
  omega

/-- Reflection sends the double residual gap into the monoid. Removing
either cross generator leaves the reflection of a single residual member. -/
theorem Minima.pfAt (m : Minima n h) (hs : SymmetricAt (spanOf n) F)
    {i j : Fin 5} (hi : i ∈ firstBlock) (hj : j ∈ secondBlock) :
    PFComplement (spanOf n) h (n i) (n j) F := by
  have hxi : i ∈ factorSupport m.left.val := m.left_support.symm ▸ hi
  have hyj : j ∈ factorSupport m.right.val := m.right_support.symm ▸ hj
  have hgap := cross_residual_gap m.separated hxi hyj
  have hleft := residual_mem_of_support m.left hxi
  have hright := residual_mem_of_support m.right hyj
  refine ⟨hs.pseudoFrobenius_iff.mpr rfl, ?_, ?_, ?_⟩
  · rw [show F - (h : ℤ) + n i + n j = F - ((h : ℤ) - n i - n j) by omega]
    exact hs.complement_of_gap hgap
  · rw [show F - (h : ℤ) + n i + n j - n i = F - ((h : ℤ) - n j) by omega]
    exact (hs _).mp hright
  · rw [show F - (h : ℤ) + n i + n j - n j = F - ((h : ℤ) - n i) by omega]
    exact (hs _).mp hleft

structure Witness (n : Fin 5 → ℕ) (h : ℕ) (F : ℤ) (i j : Fin 5) where
  w : Fin 5 → ℕ
  weight_eq : (weightedDegree n w : ℤ) = F - (h : ℤ) + n i + n j
  zero_left : w i = 0
  zero_right : w j = 0

noncomputable def chooseWitness (m : Minima n h) (hs : SymmetricAt (spanOf n) F)
    {i j : Fin 5} (hi : i ∈ firstBlock) (hj : j ∈ secondBlock) : Witness n h F i j := by
  let ex := pfComplement_coefficients n (m.pfAt hs hi hj)
  exact ⟨Classical.choose ex, (Classical.choose_spec ex).1,
    (Classical.choose_spec ex).2.1, (Classical.choose_spec ex).2.2⟩

/-- The old right index becomes the new left index. -/
def Witness.exchange {i j : Fin 5} (c : Witness n h F i j) :
    Witness (n ∘ blockSwap) h F (blockSwap.symm j) (blockSwap.symm i) where
  w := c.w ∘ blockSwap
  weight_eq := by
    rw [Reindex.weightedDegree_comp, c.weight_eq]
    simp only [Function.comp_apply, blockSwap.apply_symm_apply]
    omega
  zero_left := by simpa only [Function.comp_apply, blockSwap.apply_symm_apply] using c.zero_right
  zero_right := by simpa only [Function.comp_apply, blockSwap.apply_symm_apply] using c.zero_left

structure Four (n : Fin 5 → ℕ) (h : ℕ) (F : ℤ) where
  u : Witness n h F 0 2
  p : Witness n h F 0 3
  q : Witness n h F 1 2
  v : Witness n h F 1 3

noncomputable def chooseFour (m : Minima n h) (hs : SymmetricAt (spanOf n) F) : Four n h F where
  u := chooseWitness m hs (by decide) (by decide)
  p := chooseWitness m hs (by decide) (by decide)
  q := chooseWitness m hs (by decide) (by decide)
  v := chooseWitness m hs (by decide) (by decide)

def Four.exchange (c : Four n h F) : Four (n ∘ blockSwap) h F where
  u := c.u.exchange
  p := c.q.exchange
  q := c.p.exchange
  v := c.v.exchange

theorem Four.exchange_fifths (c : Four n h F) :
    c.exchange.u.w 4 = c.u.w 4 ∧ c.exchange.p.w 4 = c.q.w 4 ∧
    c.exchange.q.w 4 = c.p.w 4 ∧ c.exchange.v.w 4 = c.v.w 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Witness.step_weight {i j : Fin 5} (c : Witness n h F i j) :
    F - (h : ℤ) + n i + n j = StepBounds.weight n c.w := by
  simpa only [StepBounds.weight, weightedDegree, Nat.cast_sum, Nat.cast_mul] using c.weight_eq.symm

/-- Keep the surviving first-block entry, the surviving second-block entry,
and the actual fifth entry of this particular complement vector. -/
def Witness.coeff {i j : Fin 5} (c : Witness n h F i j) (k t : Fin 5) : Coeff :=
  ⟨c.w k, c.w t, c.w 4⟩

private theorem int_degree (w : Fin 5 → ℕ) :
    (weightedDegree n w : ℤ) = (w 0 : ℤ) * n 0 + (w 1 : ℤ) * n 1 +
      (w 2 : ℤ) * n 2 + (w 3 : ℤ) * n 3 + (w 4 : ℤ) * n 4 := by
  simp [weightedDegree, Fin.sum_univ_succ, add_assoc]

theorem Witness.forwardForm (r : Row n) {z t : Fin 5} (cols : Antitone.Columns z t)
    (c : Witness n r.h F 0 z) : F = aForm r z t (c.coeff 1 t) := by
  have hw := c.weight_eq
  rw [int_degree] at hw
  have hr := r.left_eq
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [c.zero_left, c.zero_right, Nat.cast_zero, zero_mul, zero_add, add_zero] at hw <;>
    dsimp [aForm, coeff] <;> linear_combination hr - hw

theorem Witness.reverseForm (r : Row n) {z t : Fin 5} (cols : Antitone.Columns z t)
    (c : Witness n r.h F 1 z) : F = Antitone.reverseForm r z t (c.coeff 0 t) := by
  have hw := c.weight_eq
  rw [int_degree] at hw
  have hr := r.left_eq
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [c.zero_left, c.zero_right, Nat.cast_zero, zero_mul, add_zero] at hw <;>
    dsimp [Antitone.reverseForm, coeff] <;> linear_combination hr - hw

structure Prepared (n : Fin 5 → ℕ) (h : ℕ) (F : ℤ) where
  minima : Minima n h
  complements : Four n h F

noncomputable def prepare (hs : SymmetricAt (spanOf n) F)
    (hn : Nonredundant n h firstBlock secondBlock 4) : Prepared n h F :=
  let m := chooseMinima hn
  ⟨m, chooseFour m hs⟩

variable {ι : Type*} {height : ι → ℕ}

/-- The reverse columns use `swapRow`, the interface for the reverse rules
in `Antitone`. Block exchange, which exchanges the two sides, is separate. -/
structure FormColumns (S : AddSubmonoid ℕ) (rows : ι → Row n) where
  u : SharedForms S rows 2 3
  p : SharedForms S rows 3 2
  q : SharedForms S (fun k ↦ MixedRules.swapRow (rows k)) 2 3
  v : SharedForms S (fun k ↦ MixedRules.swapRow (rows k)) 3 2

def forwardColumn {S : AddSubmonoid ℕ} (gap : ¬ IntMem S F) (rows : ι → Row n)
    {z t : Fin 5} (cols : Antitone.Columns z t) (c : ∀ k, Witness n (rows k).h F 0 z) :
    SharedForms S rows z t where
  f := F
  gap := gap
  coeff k := (c k).coeff 1 t
  form k := Witness.forwardForm (rows k) cols (c k)

def reverseColumn {S : AddSubmonoid ℕ} (gap : ¬ IntMem S F) (rows : ι → Row n)
    {z t : Fin 5} (cols : Antitone.Columns z t) (c : ∀ k, Witness n (rows k).h F 1 z) :
    SharedForms S (fun k ↦ MixedRules.swapRow (rows k)) z t where
  f := F
  gap := gap
  coeff k := (c k).coeff 0 t
  form k := (Witness.reverseForm (rows k) cols (c k)).trans
    (Antitone.swap_aForm (rows k) cols ((c k).coeff 0 t)).symm

def Four.columns {S : AddSubmonoid ℕ} (gap : ¬ IntMem S F) (rows : ι → Row n)
    (c : ∀ k, Four n (rows k).h F) : FormColumns S rows where
  u := forwardColumn gap rows (Or.inl ⟨rfl, rfl⟩) (fun k ↦ (c k).u)
  p := forwardColumn gap rows (Or.inr ⟨rfl, rfl⟩) (fun k ↦ (c k).p)
  q := reverseColumn gap rows (Or.inl ⟨rfl, rfl⟩) (fun k ↦ (c k).q)
  v := reverseColumn gap rows (Or.inr ⟨rfl, rfl⟩) (fun k ↦ (c k).v)

def aColumns (hs : SymmetricAt (spanOf n) F) (s : ∀ k, Prepared n (height k) F) :
    FormColumns (spanOf n) (fun k ↦ (s k).minima.aSelected.row) :=
  Four.columns (show ¬ IntMem (spanOf n) F from hs.greatest_gap.1) _ (fun k ↦ (s k).complements)

def bColumns (hs : SymmetricAt (spanOf n) F) (s : ∀ k, Prepared n (height k) F) :
    FormColumns (spanOf n) (fun k ↦ (s k).minima.bSelected.row) :=
  Four.columns (show ¬ IntMem (spanOf n) F from hs.greatest_gap.1) _ (fun k ↦ (s k).complements.exchange)

/-- The coordinate functions on the original row labels agree before any
sorting. In the B-order their middle columns occur in the opposite order. -/
theorem shared_fifths (hs : SymmetricAt (spanOf n) F) (s : ∀ k, Prepared n (height k) F) (k : ι) :
    ((bColumns hs s).u.coeff k).fifth = ((aColumns hs s).u.coeff k).fifth ∧
    ((bColumns hs s).p.coeff k).fifth = ((aColumns hs s).q.coeff k).fifth ∧
    ((bColumns hs s).q.coeff k).fifth = ((aColumns hs s).p.coeff k).fifth ∧
    ((bColumns hs s).v.coeff k).fifth = ((aColumns hs s).v.coeff k).fifth :=
  ⟨rfl, rfl, rfl, rfl⟩

section FourRows

private theorem decreasing_order (key : Fin 4 → ℕ) (hinj : Function.Injective key) :
    ∃ o : BothSides.RowOrder, StrictAnti (key ∘ o) := by
  classical
  let keys := Finset.univ.image key
  have hc : keys.card = 4 := calc
    keys.card = (Finset.univ : Finset (Fin 4)).card := Finset.card_image_of_injective _ hinj
    _ = 4 := by simp
  let rank := keys.orderEmbOfFin hc
  have pre (i : Fin 4) : ∃ j, key j = rank i.rev := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (keys.orderEmbOfFin_mem hc i.rev)
    exact ⟨j, hj⟩
  let label (i : Fin 4) : Fin 4 := Classical.choose (pre i)
  have label_eq (i : Fin 4) : key (label i) = rank i.rev := Classical.choose_spec (pre i)
  have anti : StrictAnti (key ∘ label) := by
    intro i j hij
    change key (label j) < key (label i)
    rw [label_eq j, label_eq i]
    exact rank.strictMono (Fin.rev_lt_rev.mpr hij)
  have inj : Function.Injective label := fun _ _ he ↦ anti.injective (congrArg key he)
  exact ⟨Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩), anti⟩

variable {d : Fin 4 → ℕ}

/-- Sorting on the actual minimum gives the opposite strict order on its
partner coefficient by component separation at distinct degrees. -/
theorem selected_order (s : ∀ i, Selected n (d i)) (hd : Function.Injective d) :
    ∃ o : BothSides.RowOrder, StrictAnti (fun i ↦ (s (o i)).row.a) ∧
      StrictMono (fun i ↦ (s (o i)).row.b) := by
  have inj : Function.Injective (fun i ↦ (s i).row.a) := by
    intro i j he
    by_contra hne
    rcases (s i).strict_antichain (s j) (hd.ne hne) with h | h
    · exact h.1.ne he
    · exact h.1.ne he.symm
  obtain ⟨o, ha⟩ := decreasing_order _ inj
  refine ⟨o, ha, ?_⟩
  intro i j hij
  rcases (s (o i)).strict_antichain (s (o j)) ((hd.comp o.injective).ne hij.ne) with h | h
  · exact (lt_asymm (ha hij) h.1).elim
  · exact h.2

theorem rules_in_order {S : AddSubmonoid ℕ} (hn : ∀ i, n i ∈ S)
    (s : ∀ i, Selected n (d i)) (c : FormColumns S (fun i ↦ (s i).row))
    (o : BothSides.RowOrder) (ha : StrictAnti (fun i ↦ (s (o i)).row.a))
    (hb : StrictMono (fun i ↦ (s (o i)).row.b)) :
    BothSides.Rules o (CrossRules.fifth c.u.coeff) (CrossRules.fifth c.p.coeff)
      (CrossRules.fifth c.q.coeff) (CrossRules.fifth c.v.coeff) :=
  CrossRules.bothSides_of_forms o (r := fun i ↦ (s i).row) hn (fun i ↦ (s i).geometry)
    ha hb c.u c.p c.q c.v

/-- Four distinct nonredundant degrees yield incompatible A and B rules on
the same four fifth-coordinate functions. -/
theorem four_degrees_impossible (hs : SymmetricAt (spanOf n) F) (hd : Function.Injective d)
    (hm : ∀ i, Nonredundant n (d i) firstBlock secondBlock 4) : False := by
  let raw (i : Fin 4) := prepare hs (hm i)
  obtain ⟨a, ha, hb⟩ := selected_order (fun i ↦ (raw i).minima.aSelected) hd
  let s (i : Fin 4) : Prepared n (d (a i)) F := raw (a i)
  let sa (i : Fin 4) := (s i).minima.aSelected
  let sb (i : Fin 4) := (s i).minima.bSelected
  have hgen (i : Fin 5) : n i ∈ spanOf n := AddSubmonoid.subset_closure ⟨i, rfl⟩
  have aRules := rules_in_order hgen sa (aColumns hs s) (Equiv.refl _) ha hb
  obtain ⟨b, hc, hd'⟩ := selected_order sb (hd.comp a.injective)
  have hswap (i : Fin 5) : (n ∘ blockSwap) i ∈ spanOf n := hgen (blockSwap i)
  have bRules := rules_in_order hswap sb (bColumns hs s) b hc hd'
  exact BothSides.permutation_obstruction b aRules bRules

/-- Proposition M3 for the normalized (2,2) bucket, on any finite set of actual degrees. -/
theorem nonredundant_card_le_three (hs : SymmetricAt (spanOf n) F) (D : Finset ℕ)
    (hm : ∀ h ∈ D, Nonredundant n h firstBlock secondBlock 4) : D.card ≤ 3 := by
  by_contra hlarge
  have room : 4 ≤ D.card := by omega
  let d := D.orderEmbOfCardLe room
  exact four_degrees_impossible hs d.injective (fun i ↦ hm (d i) (D.orderEmbOfCardLe_mem room i))

end FourRows

/-- Transport M3 to either ordering of a specified pair of disjoint blocks. -/
theorem nonredundant_blocks_card_le_three (hs : SymmetricAt (spanOf n) F)
    {A B : Finset (Fin 5)} {o : Fin 5} (hA : A.card = 2) (hB : B.card = 2)
    (hAB : Disjoint A B) (hoA : o ∉ A) (hoB : o ∉ B) (D : Finset ℕ)
    (hm : ∀ h ∈ D, Nonredundant n h A B o) : D.card ≤ 3 := by
  let σ := Reindex.blockPermutation hA hB hAB hoA hoB
  obtain ⟨ha, hb, ho⟩ := Reindex.blockPermutation_spec hA hB hAB hoA hoB
  have hs' : SymmetricAt (spanOf (n ∘ σ)) F := by
    simpa only [spanOf, Reindex.closure_range_comp] using hs
  apply nonredundant_card_le_three hs' D
  intro h hh
  apply (Reindex.nonredundant_iff n h σ firstBlock secondBlock 4).mpr
  change Nonredundant n h (firstBlock.map (Reindex.blockPermutation hA hB hAB hoA hoB).toEmbedding)
    (secondBlock.map (Reindex.blockPermutation hA hB hAB hoA hoB).toEmbedding)
    (Reindex.blockPermutation hA hB hAB hoA hoB 4)
  simpa only [ha, hb, ho] using hm h hh

end Bresinsky.BothSideRows
