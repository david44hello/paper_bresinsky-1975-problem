/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.StepBounds
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Five rows of one four-PF color in Proposition U4

Rows and columns are zero-based. Subscripts in rule names follow the paper's
one-based row numbers. Only the A-rule instances and antitonicity comparisons
used in the contradiction occur in the interface.
-/

@[expose] public section

namespace Bresinsky.MixedFour

/-- The three surviving coordinates of a complement factorization. For p these
are p₂, p₃, P, and for q they are q₁, q₄, Q. -/
structure Complement where
  left : Fin 5 → ℕ
  right : Fin 5 → ℕ
  fifth : Fin 5 → ℕ

variable {S : AddSubmonoid ℕ} {n : Fin 5 → ℕ} {z t : Fin 5}
variable {a b : Fin 5 → ℕ} {u p q v : Complement} {fp fq : ℤ}

/-- The p and q roles use columns z and t in opposite ways. Exchanging z and
t gives the u and v roles in the other orientation. -/
def pForm (n : Fin 5 → ℕ) (z t : Fin 5) (a b : Fin 5 → ℕ) (p : Complement)
    (i : Fin 5) : ℤ :=
  ((a i : ℤ) - 1) * n 0 + ((b i : ℤ) + p.left i) * n 1 +
    (p.right i : ℤ) * n z - n t + (p.fifth i : ℤ) * n 4

def qForm (n : Fin 5 → ℕ) (z t : Fin 5) (a b : Fin 5 → ℕ) (q : Complement)
    (i : Fin 5) : ℤ :=
  ((a i : ℤ) + q.left i) * n 0 + ((b i : ℤ) - 1) * n 1 -
    n z + (q.right i : ℤ) * n t + (q.fifth i : ℤ) * n 4

def firstCoeff (a : Fin 5 → ℕ) (q : Complement) : ℤ :=
  (a 0 : ℤ) - a 1 + a 4 + q.left 4 - q.left 1 - 1

def secondCoeff (b : Fin 5 → ℕ) (p : Complement) : ℤ :=
  (b 0 : ℤ) + p.left 0 + b 4 - b 1

/-- The expanded identity for the shared pseudo-Frobenius number. -/
def ThreeTerm (n : Fin 5 → ℕ) (z t : Fin 5) (a b : Fin 5 → ℕ)
    (p q : Complement) (fp : ℤ) : Prop :=
  fp = firstCoeff a q * n 0 + secondCoeff b p * n 1 + (p.right 0 : ℤ) * n z +
    ((q.right 4 : ℤ) - q.right 1 - 1) * n t +
    ((p.fifth 0 : ℤ) + q.fifth 4 - q.fifth 1) * n 4

/-- Only the two q forms must evaluate to the same integer. -/
theorem threeTerm_of_forms
    (hp : fp = pForm n z t a b p 0)
    (hq5 : fq = qForm n z t a b q 4) (hq2 : fq = qForm n z t a b q 1) :
    ThreeTerm n z t a b p q fp := by
  unfold ThreeTerm firstCoeff secondCoeff
  unfold pForm at hp
  unfold qForm at hq5 hq2
  linear_combination hp + hq5 - hq2

/-- The first inequality is the q step bound on rows 1 and 2. The paper has
strict growth of b between rows 2 and 5. Weak growth suffices here. -/
theorem coeffs_nonneg_of_step (hs : q.left 1 < a 0 - a 1) (hb : b 1 ≤ b 4) :
    0 ≤ firstCoeff a q ∧ 0 ≤ secondCoeff b p := by
  unfold firstCoeff secondCoeff
  constructor <;> omega

/-- Obtain those signs directly from the chosen factorization on row 2.
The two choices of z use the q and v bounds respectively. -/
theorem coeffs_nonneg_of_rows (hn : ∀ k, n k ∈ S) (r : Fin 5 → StepBounds.Row n)
    (hz : z = 2 ∨ z = 3) (hb12 : (r 0).b < (r 1).b) (hb25 : (r 1).b ≤ (r 4).b)
    (gap : ¬ IntMem S fq) {w : Fin 5 → ℕ} (hw : q.left 1 = w 0)
    (rep : fq - (r 1).h + n 1 + n z = StepBounds.weight n w) :
    0 ≤ firstCoeff (fun i ↦ (r i).a) q ∧ 0 ≤ secondCoeff (fun i ↦ (r i).b) p := by
  refine coeffs_nonneg_of_step (a := fun i ↦ (r i).a) (b := fun i ↦ (r i).b) ?_ hb25
  rw [hw]
  rcases hz with rfl | rfl
  · exact StepBounds.step_q (hn := hn) (i := r 0) (j := r 1) hb12 gap rep
  · exact StepBounds.step_v (hn := hn) (i := r 0) (j := r 1) hb12 gap rep

private theorem multiple_mem {g : ℕ} (hg : g ∈ S) {k : ℤ} (hk : 0 ≤ k) :
    IntMem S (k * (g : ℤ)) := by
  refine ⟨k.toNat * g, ?_, ?_⟩
  · simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem hg k.toNat
  · rw [Int.natCast_mul, show (k.toNat : ℤ) = k by omega]

/-- Under a strict increase in q₄, all five terms of the expanded identity
belong to the integer image of the monoid. -/
theorem fourth_le_of_gap (hn : ∀ k, n k ∈ S) (gap : ¬ IntMem S fp)
    (hid : ThreeTerm n z t a b p q fp)
    (h₁ : 0 ≤ firstCoeff a q) (h₂ : 0 ≤ secondCoeff b p)
    (h₅ : q.fifth 1 ≤ p.fifth 0 + q.fifth 4) : q.right 4 ≤ q.right 1 := by
  by_contra h
  apply gap
  unfold ThreeTerm at hid
  rw [hid]
  refine intMem_add ?_ (multiple_mem (hn 4) (by omega))
  refine intMem_add ?_ (multiple_mem (hn t) (by omega))
  refine intMem_add ?_ (multiple_mem (hn z) (by omega))
  exact intMem_add (multiple_mem (hn 0) h₁) (multiple_mem (hn 1) h₂)

/-- A-Fwd on (i,j,k) and A-Rev-Bwd on (j,k,l), with earlier entries x,y
and later entries s,t. -/
def ForwardPair (x y s t : ℕ) : Prop := (x < y → s < y) ∧ (t < s → y < s)

private theorem later_rise {x y s t : ℕ} (h : ForwardPair x y s t)
    (hr : x < y) (hne : s ≠ t) : s < t :=
  lt_of_not_ge fun hle ↦ lt_asymm (h.1 hr) (h.2 (lt_of_le_of_ne hle hne.symm))

private theorem earlier_drop {x y s t : ℕ} (h : ForwardPair x y s t)
    (hd : t < s) (hne : x ≠ y) : y < x :=
  lt_of_not_ge fun hle ↦ lt_asymm (h.1 (lt_of_le_of_ne hle hne)) (h.2 hd)

/-- The oriented order inputs. R is the right coordinate of q. The strict
implication at (4,5) compares the two final rows. -/
structure OrderInputs (U P Q V R : Fin 5 → ℕ) : Prop where
  uv1234 : ForwardPair (U 0) (U 1) (V 2) (V 3)
  uv1245 : ForwardPair (U 0) (U 1) (V 3) (V 4)
  pq1245 : ForwardPair (P 0) (P 1) (Q 3) (Q 4)
  pq2345 : ForwardPair (P 1) (P 2) (Q 3) (Q 4)
  v34_ne : V 2 ≠ V 3
  v45_ne : V 3 ≠ V 4
  q45_ne : Q 3 ≠ Q 4
  p23_ne : P 1 ≠ P 2
  revFwdQ455 : Q 3 < Q 4 → V 4 < Q 4
  revFwdV455 : V 3 < V 4 → Q 4 < V 4
  bwdP223 : P 2 < P 1 → Q 1 < P 1
  anti45 : Q 4 < Q 3 → R 3 < R 4
  anti24 : R 3 < R 1 → Q 1 < Q 3
  revFwdQ245 : Q 1 < Q 3 → V 4 < Q 3
  revFwdV344 : V 2 < V 3 → Q 3 < V 3

/-- The inputs needed after choosing which column rises first. -/
structure Branch (n : Fin 5 → ℕ) (z t : Fin 5) (a b : Fin 5 → ℕ)
    (u p q v : Complement) (fp : ℤ) : Prop where
  order : OrderInputs u.fifth p.fifth q.fifth v.fifth q.right
  first_nonneg : 0 ≤ firstCoeff a q
  second_nonneg : 0 ≤ secondCoeff b p
  identity : ThreeTerm n z t a b p q fp

/-- The five-row obstruction when U₁ < U₂. -/
theorem oriented_obstruction (hn : ∀ k, n k ∈ S) (gap : ¬ IntMem S fp)
    (h : Branch n z t a b u p q v fp) (rise : u.fifth 0 < u.fifth 1)
    (p12_ne : p.fifth 0 ≠ p.fifth 1) : False := by
  -- 1. F3 twice.
  have v34 := later_rise h.order.uv1234 rise h.order.v34_ne
  have v45 := later_rise h.order.uv1245 rise h.order.v45_ne
  -- 2. F2 excludes a concurrent Q rise at (4,5).
  have q45 : q.fifth 4 < q.fifth 3 := lt_of_not_ge fun hle ↦
    lt_asymm (h.order.revFwdQ455 (lt_of_le_of_ne hle h.order.q45_ne))
      (h.order.revFwdV455 v45)
  -- 3. Contrapose F4 twice.
  have p12 := earlier_drop h.order.pq1245 q45 p12_ne
  have p23 := earlier_drop h.order.pq2345 q45 h.order.p23_ne
  -- 4. A-Bwd gives Q₂ < P₂ < P₁.
  have q2p1 := (h.order.bwdP223 p23).trans p12
  -- 5. The PF gap bounds q₄(5), then strict antitonicity gives Q₂ < Q₄.
  have qright := fourth_le_of_gap hn gap h.identity h.first_nonneg h.second_nonneg (by omega)
  have q24 := h.order.anti24 ((h.order.anti45 q45).trans_le qright)
  -- 6. A-Rev-Fwd gives V₅ < Q₄.
  have v5q4 := h.order.revFwdQ245 q24
  -- 7. The opposite A-Rev-Fwd comparison gives Q₄ < V₄ < V₅.
  exact lt_asymm v5q4 ((h.order.revFwdV344 v34).trans v45)

/-- One entry in the PF palette and four independently chosen entries (u,p;q,v). -/
abbrev PFEntry (S : AddSubmonoid ℕ) := {f : ℤ // IsPseudoFrobenius S f}
abbrev FourColors (S : AddSubmonoid ℕ) :=
  (PFEntry S × PFEntry S) × (PFEntry S × PFEntry S)

/-- Five sorted rows of one color. Each orientation requests its identity
and its order inputs only under the corresponding initial rise. -/
structure FiveRows (n : Fin 5 → ℕ) (color : FourColors S) where
  a : Fin 5 → ℕ
  b : Fin 5 → ℕ
  u : Complement
  p : Complement
  q : Complement
  v : Complement
  u12_ne : u.fifth 0 ≠ u.fifth 1
  p12_ne : p.fifth 0 ≠ p.fifth 1
  bwdU112 : u.fifth 1 < u.fifth 0 → p.fifth 0 < u.fifth 0
  bwdP112 : p.fifth 1 < p.fifth 0 → u.fifth 0 < p.fifth 0
  onU : u.fifth 0 < u.fifth 1 → Branch n 2 3 a b u p q v color.1.2.val
  onP : u.fifth 1 < u.fifth 0 → p.fifth 0 < p.fifth 1 →
    Branch n 3 2 a b p u v q color.1.1.val

/-- F1 selects the orientation. Swapping the two right columns also exchanges
u with p and q with v. -/
theorem fiveRow_obstruction (hn : ∀ k, n k ∈ S) {color : FourColors S}
    (r : FiveRows n color) : False := by
  rcases lt_or_gt_of_ne r.u12_ne with hu | hu
  · exact oriented_obstruction hn color.1.2.property.1 (r.onU hu) hu r.p12_ne
  · have hp : r.p.fifth 0 < r.p.fifth 1 := lt_of_not_ge fun hle ↦
      lt_asymm (r.bwdU112 hu) (r.bwdP112 (lt_of_le_of_ne hle r.p12_ne.symm))
    exact oriented_obstruction hn color.1.1.property.1 (r.onP hu hp) hp r.u12_ne

def palette4 (p : Finset (PFEntry S)) : Finset (FourColors S) :=
  (p.product p).product (p.product p)

/-- Four-color pigeonhole. The geometric bridge supplies sorted row data from
any five distinct members of one fiber of the actual coloring. -/
theorem card_le_four_mul_pow_four {α : Type*} (hn : ∀ k, n k ∈ S) (s : Finset α)
    (palette : Finset (PFEntry S)) (color : α → FourColors S)
    (maps : ∀ x ∈ s, color x ∈ palette4 palette)
    (rows : ∀ c ∈ palette4 palette,
      (Fin 5 ↪ ↥(s.filter (fun x ↦ color x = c))) → Nonempty (FiveRows n c)) :
    s.card ≤ 4 * palette.card ^ 4 := by
  classical
  have fiber (c : FourColors S) (hc : c ∈ palette4 palette) :
      (s.filter (fun x ↦ color x = c)).card ≤ 4 := by
    by_contra h
    let T := s.filter (fun x ↦ color x = c)
    have hcard : Fintype.card (Fin 5) ≤ Fintype.card ↥T := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using (show 5 ≤ T.card by
        change 5 ≤ (s.filter (fun x ↦ color x = c)).card
        omega)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨r⟩ := rows c hc e
    exact fiveRow_obstruction hn r
  calc
    s.card ≤ 4 * (palette4 palette).card :=
      Finset.card_le_mul_card_image_of_maps_to (f := color) maps 4 fiber
    _ = 4 * palette.card ^ 4 := by
      simp only [palette4, Finset.product_eq_sprod, Finset.card_product]
      ring

end Bresinsky.MixedFour
