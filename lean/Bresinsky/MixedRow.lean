/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.Antitone
public import Bresinsky.CrossGaps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! # Choosing and ordering the actual mixed rows of Section 5

The blocks are written with zero-based generator indices. A selected row
retains both points of the factorization fiber and their component separation.
The first coefficient is minimized over all positive first-block pairs. The
opposite point comes from the witnesses for the appropriate mixed bucket.
-/

@[expose] public section

namespace Bresinsky.MixedRow

abbrev firstBlock : Finset (Fin 5) := {0, 1}
abbrev secondBlock : Finset (Fin 5) := {2, 3}
abbrev threeBlock : Finset (Fin 5) := insert 4 secondBlock
abbrev Degree (n : Fin 5 → ℕ) := {h : ℕ // InMixed n h firstBlock secondBlock 4}

variable {n : Fin 5 → ℕ} {h k : ℕ}

/-- The degree's bucket determines which opposite support is selected. -/
def RightCase (y : FactorFiber n h) : Prop :=
  (Nonredundant n h firstBlock secondBlock 4 ∧ factorSupport y.val = secondBlock) ∨
  (Opposed n h firstBlock threeBlock ∧ factorSupport y.val = threeBlock)

structure Selected (n : Fin 5 → ℕ) (h : ℕ) where
  left : FactorFiber n h
  right : FactorFiber n h
  left_support : factorSupport left.val = firstBlock
  right_case : RightCase right
  separated : ¬ (presentationFiberGraph n ∅ h).Reachable left right
  minimal : ∀ a b : ℕ, 0 < a → 0 < b → a * n 0 + b * n 1 = h → left.val 0 ≤ a

theorem Selected.mixed (s : Selected n h) : InMixed n h firstBlock secondBlock 4 :=
  Or.elim s.right_case (fun c => Or.inl c.1) (fun c => Or.inr c.1)

theorem Selected.opposed (s : Selected n h) : Opposed n h firstBlock (factorSupport s.right.val) :=
  ⟨s.left, s.right, s.left_support, rfl, s.separated⟩

theorem Selected.right_support (s : Selected n h) :
    factorSupport s.right.val = secondBlock ∨ factorSupport s.right.val = threeBlock :=
  Or.elim s.right_case (fun c => Or.inl c.2) (fun c => Or.inr c.2)

theorem right_bounds (s : Selected n h) :
    secondBlock ⊆ factorSupport s.right.val ∧ factorSupport s.right.val ⊆ threeBlock := by
  rcases s.right_support with ht | ht <;> rw [ht]
  · exact ⟨fun _ hi => hi, fun _ hi => Finset.mem_insert_of_mem hi⟩
  · exact ⟨fun _ hi => Finset.mem_insert_of_mem hi, fun _ hi => hi⟩

private theorem zero_outside {w : Fin 5 → ℕ} {i : Fin 5}
    (hz : i ∉ factorSupport w) : w i = 0 := by
  have hn : ¬ 0 < w i := fun hp => hz ((mem_factorSupport w i).mpr hp)
  omega

private theorem degree_five (w : Fin 5 → ℕ) :
    weightedDegree n w = w 0 * n 0 + w 1 * n 1 + w 2 * n 2 + w 3 * n 3 + w 4 * n 4 := by
  simp [weightedDegree, Fin.sum_univ_succ, add_assoc]

private theorem left_degree (x : FactorFiber n h) (hs : factorSupport x.val = firstBlock) :
    x.val 0 * n 0 + x.val 1 * n 1 = h := by
  have hz (i : Fin 5) (hi : i ∉ firstBlock) : x.val i = 0 :=
    zero_outside (w := x.val) (i := i) (by rw [hs]; exact hi)
  simpa only [degree_five, hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
    zero_mul, add_zero] using x.property

private theorem right_degree (s : Selected n h) :
    s.right.val 2 * n 2 + s.right.val 3 * n 3 + s.right.val 4 * n 4 = h := by
  have hz (i : Fin 5) (hi : i ∉ threeBlock) : s.right.val i = 0 :=
    zero_outside (w := s.right.val) (i := i) (fun hm => hi ((right_bounds s).2 hm))
  simpa only [degree_five, hz 0 (by decide), hz 1 (by decide), zero_mul, zero_add]
    using s.right.property

/-- The StepBounds row uses the entries of the two selected fiber points. -/
def Selected.row (s : Selected n h) : StepBounds.Row n where
  h := h
  a := s.left.val 0
  b := s.left.val 1
  c := s.right.val 2
  d := s.right.val 3
  e := s.right.val 4
  left_eq := by exact_mod_cast (left_degree s.left s.left_support).symm
  right_eq := by exact_mod_cast (right_degree s).symm
  c_pos := (mem_factorSupport s.right.val 2).mp ((right_bounds s).1 (by decide : 2 ∈ secondBlock))
  d_pos := (mem_factorSupport s.right.val 3).mp ((right_bounds s).1 (by decide : 3 ∈ secondBlock))

@[simp] theorem Selected.row_h (s : Selected n h) : s.row.h = h := rfl

theorem Selected.geometry (s : Selected n h) : Antitone.Geometry s.row := by
  apply Antitone.geometry_of_mixed (r := s.row) s.mixed
  · exact (mem_factorSupport s.left.val 0).mp (by rw [s.left_support]; decide)
  · exact (mem_factorSupport s.left.val 1).mp (by rw [s.left_support]; decide)
  · exact s.minimal

private def pair (a b : ℕ) : Fin 5 → ℕ := ![a, b, 0, 0, 0]

private theorem pair_degree (a b : ℕ) : weightedDegree n (pair a b) = a * n 0 + b * n 1 := by
  rw [degree_five]
  change a * n 0 + b * n 1 + 0 * n 2 + 0 * n 3 + 0 * n 4 = a * n 0 + b * n 1
  simp

private theorem original_pair (hm : InMixed n h firstBlock secondBlock 4) :
    ∃ u y : FactorFiber n h, factorSupport u.val = firstBlock ∧ RightCase y ∧
      ¬ (presentationFiberGraph n ∅ h).Reachable u y := by
  rcases hm with small | large
  · obtain ⟨u, y, hu, hy, sep⟩ := small.1
    exact ⟨u, y, hu, Or.inl ⟨small, hy⟩, sep⟩
  · obtain ⟨u, y, hu, hy, sep⟩ := large
    exact ⟨u, y, hu, Or.inr ⟨⟨u, y, hu, hy, sep⟩, hy⟩, sep⟩

theorem exists_selected (hm : InMixed n h firstBlock secondBlock 4) : Nonempty (Selected n h) := by
  classical
  obtain ⟨u, y, hu, hy, sep⟩ := original_pair hm
  let good (a : ℕ) := 0 < a ∧ ∃ b : ℕ, 0 < b ∧ a * n 0 + b * n 1 = h
  have hu0 : 0 ∈ factorSupport u.val := by rw [hu]; decide
  have hu1 : 1 ∈ factorSupport u.val := by rw [hu]; decide
  have ex : ∃ a, good a :=
    ⟨u.val 0, (mem_factorSupport ..).mp hu0, u.val 1, (mem_factorSupport ..).mp hu1,
      left_degree u hu⟩
  let a := Nat.find ex
  obtain ⟨ha, b, hb, hab⟩ : good a := Nat.find_spec ex
  let x : FactorFiber n h := ⟨pair a b, (pair_degree a b).trans hab⟩
  have hx0 : 0 ∈ factorSupport x.val := (mem_factorSupport ..).mpr ha
  have hx1 : 1 ∈ factorSupport x.val := (mem_factorSupport ..).mpr hb
  have contains : firstBlock ⊆ factorSupport x.val := by
    intro i hi
    rcases Finset.mem_insert.mp hi with he | he
    · rw [he]
      exact hx0
    · have he' : i = 1 := Finset.mem_singleton.mp he
      rw [he']
      exact hx1
  have hx := mixed_first_block_rigid (A := firstBlock) (B := secondBlock) (o := (4 : Fin 5))
    (by decide) ⟨0, by decide⟩ hm x contains
  have link : (presentationFiberGraph n ∅ h).Reachable u x := reachable_of_shared_index hu0 hx0
  refine ⟨⟨x, y, hx, hy, fun hxy => sep (link.trans hxy), ?_⟩⟩
  intro a' b' ha' hb' hab'
  change Nat.find ex ≤ a'
  exact Nat.find_min' ex (show good a' from ⟨ha', b', hb', hab'⟩)

noncomputable def chooseRow (hm : InMixed n h firstBlock secondBlock 4) : Selected n h :=
  Classical.choice (exists_selected hm)

/-- Transport the lower row's opposite factorization to the upper row's
degree. A nonzero difference hits the upper first block, and the transported
point still contains vertex 2, which also belongs to the upper opposite point.
The resulting two graph paths violate the upper row's component separation. -/
theorem Selected.eq_of_le_le (s : Selected n h) (t : Selected n k)
    (ha : s.row.a ≤ t.row.a) (hb : s.row.b ≤ t.row.b) : h = k := by
  change s.left.val 0 ≤ t.left.val 0 at ha
  change s.left.val 1 ≤ t.left.val 1 at hb
  let da := t.left.val 0 - s.left.val 0
  let db := t.left.val 1 - s.left.val 1
  have ea : s.left.val 0 + da = t.left.val 0 := by dsimp [da]; omega
  have eb : s.left.val 1 + db = t.left.val 1 := by dsimp [db]; omega
  have balance : h + (da * n 0 + db * n 1) = k := calc
    h + (da * n 0 + db * n 1) =
        (s.left.val 0 * n 0 + s.left.val 1 * n 1) + (da * n 0 + db * n 1) :=
      congrArg (fun v : ℕ => v + (da * n 0 + db * n 1)) (left_degree s.left s.left_support).symm
    _ = (s.left.val 0 + da) * n 0 + (s.left.val 1 + db) * n 1 := by ring
    _ = k := by rw [ea, eb]; exact left_degree t.left t.left_support
  by_cases zero : da = 0 ∧ db = 0
  · simpa [zero.1, zero.2] using balance
  exfalso
  let w : FactorFiber n k := ⟨s.right.val + pair da db, by
    rw [weightedDegree_add, s.right.property, pair_degree]
    exact balance⟩
  have fromLeft (i : Fin 5) (hi : i ∈ firstBlock) (hp : 0 < pair da db i) :
      (presentationFiberGraph n ∅ k).Reachable t.left w := by
    apply reachable_of_shared_index (i := i)
    · rw [t.left_support]
      exact hi
    · apply (mem_factorSupport ..).mpr
      change 0 < s.right.val i + pair da db i
      omega
  have path : (presentationFiberGraph n ∅ k).Reachable t.left w := by
    rcases (show 0 < da ∨ 0 < db by omega) with pos | pos
    · exact fromLeft 0 (by decide) pos
    · exact fromLeft 1 (by decide) pos
  have hw2 : 2 ∈ factorSupport w.val := by
    apply (mem_factorSupport ..).mpr
    change 0 < s.right.val 2 + 0
    exact (show 0 < s.right.val 2 from s.row.c_pos)
  have ht2 : 2 ∈ factorSupport t.right.val := (mem_factorSupport ..).mpr t.row.c_pos
  exact t.separated (path.trans (reachable_of_shared_index hw2 ht2))

/-- Distinct mixed degrees have strictly opposite orders on a and b. -/
theorem Selected.strict_antichain (s : Selected n h) (t : Selected n k) (hne : h ≠ k) :
    (s.row.a < t.row.a ∧ t.row.b < s.row.b) ∨
    (t.row.a < s.row.a ∧ s.row.b < t.row.b) := by
  have noUp : ¬ (s.row.a ≤ t.row.a ∧ s.row.b ≤ t.row.b) :=
    fun p => hne (s.eq_of_le_le t p.1 p.2)
  have noDown : ¬ (t.row.a ≤ s.row.a ∧ t.row.b ≤ s.row.b) :=
    fun p => hne (t.eq_of_le_le s p.1 p.2).symm
  omega

noncomputable def chosenA (d : Degree n) : ℕ := (chooseRow d.property).row.a

/-- A key for sorting any finite family of distinct mixed degrees. -/
theorem chosenA_injective : Function.Injective (chosenA (n := n)) := by
  intro d e he
  apply Subtype.ext
  by_contra hne
  rcases (chooseRow d.property).strict_antichain (chooseRow e.property) hne with hlt | hgt
  · exact hlt.1.ne he
  · exact hgt.1.ne he.symm

/-- Cross-pair complements depend on the conductor of the monoid generated
by the labeled tuple, so the same statement applies after permuting its labels. -/
theorem Selected.pfComplement (s : Selected n h)
    (hc : HasConductor (AddSubmonoid.closure (Set.range n)))
    {i j : Fin 5} (hi : i ∈ firstBlock) (hj : j ∈ secondBlock) :
    ∃ f : ℤ, PFComplement (AddSubmonoid.closure (Set.range n)) h (n i) (n j) f :=
  mixed_pfComplement hc s.mixed hi hj

end Bresinsky.MixedRow
