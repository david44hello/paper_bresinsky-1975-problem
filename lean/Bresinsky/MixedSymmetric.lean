/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedQuadratic
public import Bresinsky.Type
import Bresinsky.CrossRules
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Four degrees in a normalized symmetric mixed bucket -/

@[expose] public section

namespace Bresinsky.MixedSymmetric

open MixedRow (Degree firstBlock secondBlock chooseRow)
open MixedRules (Coeff SharedForms swapRow)
open StepBounds (Row)
open MixedFour (Branch Complement)

variable {n : Fin 5 → ℕ} {S : AddSubmonoid ℕ} {F : ℤ}

private abbrev generated (n : Fin 5 → ℕ) := AddSubmonoid.closure (Set.range n)
private abbrev Rows (n : Fin 5 → ℕ) := Fin 5 → Row n
private abbrev revRows (r : Rows n) := fun i => swapRow (r i)

private theorem fixedPF {h : ℕ} (s : MixedRow.Selected n h)
    (hc : HasConductor (generated n)) (hs : SymmetricAt (generated n) F)
    {i j : Fin 5} (hi : i ∈ firstBlock) (hj : j ∈ secondBlock) :
    PFComplement (generated n) h (n i) (n j) F := by
  obtain ⟨f, hf⟩ := s.pfComplement hc hi hj
  obtain rfl := hs.pseudoFrobenius_iff.mp hf.isPF
  exact hf

private noncomputable def forwardColumn (r : Rows n) {z t : Fin 5}
    (cols : Antitone.Columns z t)
    (cert : ∀ i, PFComplement (generated n) (r i).h (n 0) (n z) F) :
    SharedForms (generated n) r z t where
  f := F
  gap := (cert 0).isPF.1
  coeff i := Classical.choose (pf_forward_form (r i) cols (cert i))
  form i := Classical.choose_spec (pf_forward_form (r i) cols (cert i))

private noncomputable def reverseColumn (r : Rows n) {z t : Fin 5}
    (cols : Antitone.Columns z t)
    (cert : ∀ i, PFComplement (generated n) (r i).h (n 1) (n z) F) :
    SharedForms (generated n) (revRows r) z t where
  f := F
  gap := (cert 0).isPF.1
  coeff i := Classical.choose (pf_reverse_form (r i) cols (cert i))
  form i := (Classical.choose_spec (pf_reverse_form (r i) cols (cert i))).trans
    (Antitone.swap_aForm (r i) cols _).symm

private def pack (c : Fin 5 → Coeff) : Complement where
  left i := (c i).second
  right i := (c i).side
  fifth i := (c i).fifth

private theorem flipCols {z t : Fin 5} (h : Antitone.Columns z t) : Antitone.Columns t z :=
  h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)

private theorem revForm {r : Rows n} {z t : Fin 5} (cols : Antitone.Columns z t)
    (q : SharedForms S (revRows r) z t) (i : Fin 5) :
    q.f = Antitone.reverseForm (r i) z t (q.coeff i) :=
  (q.form i).trans (Antitone.swap_aForm (r i) cols (q.coeff i))

/-- In either orientation the surviving left coefficient on row 1 is
strictly smaller than the first step in a. -/
private theorem firstStep {r : Rows n} {z t : Fin 5} (hn : ∀ k, n k ∈ S)
    (cols : Antitone.Columns z t) (q : SharedForms S (revRows r) z t)
    (hb : (r 0).b < (r 1).b) : (q.coeff 1).second < (r 0).a - (r 1).a := by
  have eqn := revForm (r := r) cols q 1
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact StepBounds.step_q (hn := hn) (i := r 0) (j := r 1)
      (q := ![(q.coeff 1).second, 0, 0, (q.coeff 1).side, (q.coeff 1).fifth])
      hb q.gap (by
        rw [eqn, (r 1).left_eq]
        simp [Antitone.reverseForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)
  · exact StepBounds.step_v (hn := hn) (i := r 0) (j := r 1)
      (v := ![(q.coeff 1).second, 0, (q.coeff 1).side, 0, (q.coeff 1).fifth])
      hb q.gap (by
        rw [eqn, (r 1).left_eq]
        simp [Antitone.reverseForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)

/-- The same calculation works with the right-hand generators in either order. -/
private theorem branch {r : Rows n} {z t : Fin 5}
    (hn : ∀ k, n k ∈ S) (hb : StrictMono (fun i => (r i).b))
    (cols : Antitone.Columns z t)
    (u : SharedForms S r z t) (p : SharedForms S r t z)
    (q : SharedForms S (revRows r) z t) (v : SharedForms S (revRows r) t z)
    (rules : CrossRules.ARules u.coeff p.coeff q.coeff v.coeff) :
    Branch n z t (fun i => (r i).a) (fun i => (r i).b)
      (pack u.coeff) (pack p.coeff) (pack q.coeff) (pack v.coeff) p.f := by
  have signs := MixedFour.coeffs_nonneg_of_step (a := fun i => (r i).a) (b := fun i => (r i).b)
    (q := pack q.coeff) (p := pack p.coeff) (firstStep hn cols q (hb (by decide : (0 : Fin 5) < 1)))
    (hb.monotone (by decide : (1 : Fin 5) ≤ 4))
  refine ⟨CrossRules.orderInputs rules, signs.1, signs.2, ?_⟩
  apply MixedFour.threeTerm_of_forms (fq := q.f)
  · exact (p.form 0).trans (by
      dsimp [MixedRules.aForm, MixedFour.pForm, pack]
      ring)
  · exact revForm (r := r) cols q 4
  · exact revForm (r := r) cols q 1

private theorem fiveWitnesses {r : Rows n}
    (hn : ∀ k, n k ∈ S) (geo : ∀ i, Antitone.Geometry (r i))
    (ha : StrictAnti (fun i => (r i).a)) (hb : StrictMono (fun i => (r i).b))
    (u : SharedForms S r 2 3) (p : SharedForms S r 3 2)
    (q : SharedForms S (revRows r) 2 3) (v : SharedForms S (revRows r) 3 2)
    (fu : IsPseudoFrobenius S u.f) (fp : IsPseudoFrobenius S p.f)
    (fq : IsPseudoFrobenius S q.f) (fv : IsPseudoFrobenius S v.f) :
    False := by
  have c23 : Antitone.Columns 2 3 := Or.inl ⟨rfl, rfl⟩
  have c32 : Antitone.Columns 3 2 := flipCols c23
  let color : MixedFour.FourColors S := ((⟨u.f, fu⟩, ⟨p.f, fp⟩), (⟨q.f, fq⟩, ⟨v.f, fv⟩))
  have rules := CrossRules.aRules (rows := r) hn geo ha hb u p q v
  have mirror : CrossRules.ARules p.coeff u.coeff v.coeff q.coeff :=
    ⟨rules.pFront, rules.uFront, rules.vFront, rules.qFront⟩
  apply MixedFour.fiveRow_obstruction (color := color) hn
  refine {
    a := fun i => (r i).a
    b := fun i => (r i).b
    u := pack u.coeff
    p := pack p.coeff
    q := pack q.coeff
    v := pack v.coeff
    u12_ne := (rules.uFront.opposite (i := 0) (j := 1) (by decide) ⟨2, by decide⟩).fifth_ne
    p12_ne := (rules.pFront.opposite (i := 0) (j := 1) (by decide) ⟨2, by decide⟩).fifth_ne
    bwdU112 := fun drop =>
      (rules.uFront.bwd (r := 0) (i := 0) (j := 1) le_rfl (by decide) ⟨2, by decide⟩ drop).1
    bwdP112 := fun drop =>
      (rules.pFront.bwd (r := 0) (i := 0) (j := 1) le_rfl (by decide) ⟨2, by decide⟩ drop).1
    onU := ?_
    onP := ?_ }
  · intro _
    exact branch (r := r) hn hb c23 u p q v rules
  · intro _ _
    exact branch (r := r) hn hb c32 p u v q mirror

/-- Five actual mixed degrees, sorted by their chosen a, cannot share one
PF value in each of the four cross-pairs. Each column has its own value. -/
theorem five_shared_complements (d : Fin 5 → Degree n)
    (dec : StrictAnti (fun i => MixedRow.chosenA (d i))) {fu fp fq fv : ℤ}
    (hu : ∀ i, PFComplement (AddSubmonoid.closure (Set.range n)) (d i).val (n 0) (n 2) fu)
    (hp : ∀ i, PFComplement (AddSubmonoid.closure (Set.range n)) (d i).val (n 0) (n 3) fp)
    (hq : ∀ i, PFComplement (AddSubmonoid.closure (Set.range n)) (d i).val (n 1) (n 2) fq)
    (hv : ∀ i, PFComplement (AddSubmonoid.closure (Set.range n)) (d i).val (n 1) (n 3) fv) :
    False := by
  let sel (i : Fin 5) : MixedRow.Selected n (d i).val := chooseRow (d i).property
  let r : Rows n := fun i => (sel i).row
  have geo (i : Fin 5) : Antitone.Geometry (r i) := (sel i).geometry
  have ha : StrictAnti (fun i => (r i).a) := dec
  have hb : StrictMono (fun i => (r i).b) := by
    intro i j hij
    apply lt_of_not_ge
    intro hji
    have hd : d j = d i := Subtype.ext ((sel j).eq_of_le_le (sel i) (ha hij).le hji)
    exact (dec hij).ne (congrArg (MixedRow.chosenA (n := n)) hd)
  have hn (k : Fin 5) : n k ∈ generated n := AddSubmonoid.subset_closure ⟨k, rfl⟩
  have c23 : Antitone.Columns 2 3 := Or.inl ⟨rfl, rfl⟩
  have c32 : Antitone.Columns 3 2 := flipCols c23
  let u := forwardColumn r c23 (F := fu) hu
  let p := forwardColumn r c32 (F := fp) hp
  let q := reverseColumn r c23 (F := fq) hq
  let v := reverseColumn r c32 (F := fv) hv
  exact fiveWitnesses (r := r) hn geo ha hb u p q v
    (hu 0).isPF (hp 0).isPF (hq 0).isPF (hv 0).isPF

/-- Bound on any finite family of distinct degrees in the normalized mixed bucket. -/
theorem card_degrees_le (hc : HasConductor (AddSubmonoid.closure (Set.range n)))
    (hs : SymmetricAt (AddSubmonoid.closure (Set.range n)) F)
    (s : Finset (Degree n)) : s.card ≤ 4 := by
  by_contra h
  obtain ⟨d, _, dec⟩ := MixedQuadratic.exists_decreasing_rows (m := 5) s (by omega)
  apply five_shared_complements d dec (fu := F) (fp := F) (fq := F) (fv := F)
  all_goals
    intro i
    exact fixedPF (chooseRow (d i).property) hc hs (by decide) (by decide)

/-- The symmetric mixed-union bound for actual degrees of the labeled generators. -/
theorem mixed_union_bound (n : Fin 5 → ℕ) {F : ℤ}
    (hc : HasConductor (AddSubmonoid.closure (Set.range n)))
    (hs : SymmetricAt (AddSubmonoid.closure (Set.range n)) F)
    (s : Finset ℕ) (hm : ∀ h ∈ s, InMixed n h firstBlock secondBlock 4) : s.card ≤ 4 := by
  let liftDegree : ↥s ↪ Degree n :=
    ⟨fun d => ⟨d.val, hm d.val d.property⟩,
      fun _ _ eq => Subtype.ext (congrArg (fun d : Degree n => d.val) eq)⟩
  simpa only [Finset.card_map, Finset.card_attach] using
    (card_degrees_le hc hs (s.attach.map liftDegree))

end Bresinsky.MixedSymmetric
