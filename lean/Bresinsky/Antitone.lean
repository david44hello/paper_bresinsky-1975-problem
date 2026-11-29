/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.MixedRules
public import Bresinsky.MixedSupports
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Strict antitonicity for a chosen mixed row

Generator indices are zero-based. The u and q complements survive in column
3, the p and v complements in column 2. In both orientations the minimum is
taken on the original first coefficient of a positive two-generator
factorization. The reverse argument needs a row before the compared pair.
-/

@[expose] public section

namespace Bresinsky.Antitone

open StepBounds (Row)
open MixedRules (Coeff SharedForms aForm SideReversal)

variable {n : Fin 5 → ℕ} {S : AddSubmonoid ℕ}

/-- Minimality among factorizations with support exactly the first block. -/
def MinimumA (r : Row n) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x * n 0 + y * n 1 = r.h → r.a ≤ x

structure Geometry (r : Row n) : Prop where
  a_pos : 0 < r.a
  b_pos : 0 < r.b
  support (w : FactorFiber n r.h) : 0 < w.val 0 → 0 < w.val 1 →
    w.val 2 = 0 ∧ w.val 3 = 0 ∧ w.val 4 = 0
  minimum : MinimumA r

/-- In the (2,3) case every extra vertex meets the opposite component. In
the nonredundant (2,2) case a factorization on the first block and the fifth
vertex would realize an excluded (2,3) opposition. The two positivity
proofs and the minimizing choice refer to the factorization in `r.left_eq`. -/
theorem geometry_of_mixed {r : Row n} (hm : InMixed n r.h {0, 1} {2, 3} 4)
    (ha : 0 < r.a) (hb : 0 < r.b) (hmin : MinimumA r) : Geometry r := by
  refine ⟨ha, hb, ?_, hmin⟩
  intro w hx hy
  have contains : ({0, 1} : Finset (Fin 5)) ⊆ factorSupport w.val := by
    intro v hv
    rcases Finset.mem_insert.mp hv with h | h
    · subst v
      exact (mem_factorSupport ..).mpr hx
    · have he : v = 1 := Finset.mem_singleton.mp h
      subst v
      exact (mem_factorSupport ..).mpr hy
  have hs := mixed_first_block_rigid (A := {0, 1}) (B := {2, 3}) (o := (4 : Fin 5))
    (by decide) (by decide) hm w contains
  have outside (k : Fin 5) (hk : k ∉ ({0, 1} : Finset (Fin 5))) : w.val k = 0 := by
    have hn : ¬ 0 < w.val k := by
      intro h
      have hm' := (mem_factorSupport w.val k).mpr h
      rw [hs] at hm'
      exact hk hm'
    omega
  exact ⟨outside 2 (by decide), outside 3 (by decide), outside 4 (by decide)⟩

abbrev Columns (z t : Fin 5) : Prop := (z = 2 ∧ t = 3) ∨ (z = 3 ∧ t = 2)

private theorem inner_column {z t : Fin 5} (cols : Columns z t) : t = 2 ∨ t = 3 :=
  cols.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)

/-- Both coordinates are distinct, and either comparison determines the other. -/
structure Opposite (x y : Coeff) : Prop where
  fifth_ne : x.fifth ≠ y.fifth
  side_ne : x.side ≠ y.side
  rise_iff : x.fifth < y.fifth ↔ y.side < x.side
  drop_iff : y.fifth < x.fifth ↔ x.side < y.side

private theorem zero_extra {r : Row n} (g : Geometry r) {t : Fin 5}
    (ht : t = 2 ∨ t = 3) {x y s e : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hw : x * n 0 + y * n 1 + s * n t + e * n 4 = r.h) : s = 0 ∧ e = 0 := by
  rcases ht with rfl | rfl
  · let w : Fin 5 → ℕ := ![x, y, s, 0, e]
    have hd : weightedDegree n w = r.h := by
      rw [← hw]
      simp [weightedDegree, w, Fin.sum_univ_succ, add_assoc]
    have h := g.support ⟨w, hd⟩ hx hy
    exact ⟨h.1, h.2.2⟩
  · let w : Fin 5 → ℕ := ![x, y, 0, s, e]
    have hd : weightedDegree n w = r.h := by
      rw [← hw]
      simp [weightedDegree, w, Fin.sum_univ_succ, add_assoc]
    have h := g.support ⟨w, hd⟩ hx hy
    exact ⟨h.2.1, h.2.2⟩

/-- An integral substitution with positive first two entries and nonnegative
remaining entries gives an actual point of the natural factorization fiber. -/
private theorem substitution {r : Row n} (g : Geometry r) {t : Fin 5}
    (ht : t = 2 ∨ t = 3) {x y s e : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hs : 0 ≤ s) (he : 0 ≤ e)
    (rep : (r.h : ℤ) = x * n 0 + y * n 1 + s * n t + e * n 4) :
    s = 0 ∧ e = 0 ∧ (r.a : ℤ) ≤ x := by
  have hx' : 0 < x.toNat := by omega
  have hy' : 0 < y.toNat := by omega
  have hw : x.toNat * n 0 + y.toNat * n 1 + s.toNat * n t + e.toNat * n 4 = r.h := by
    exact_mod_cast (show (x.toNat : ℤ) * n 0 + (y.toNat : ℤ) * n 1 +
      (s.toNat : ℤ) * n t + (e.toNat : ℤ) * n 4 = r.h from by
        simpa only [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le,
          Int.toNat_of_nonneg hs, Int.toNat_of_nonneg he] using rep.symm)
  obtain ⟨zs, ze⟩ := zero_extra g ht hx' hy' hw
  have hmin := g.minimum x.toNat y.toNat hx' hy' (by simpa [zs, ze] using hw)
  exact ⟨by omega, by omega, by omega⟩

/-- The two rows where the substitutions take place. At `l` we can spend A
copies of the first generator. At `r` we can spend B of the second. In both
cases the two block coefficients stay positive. -/
private theorem opposite_of_trade {l r : Row n} (gl : Geometry l) (gr : Geometry r)
    {t : Fin 5} (ht : t = 2 ∨ t = 3) {x y : Coeff} {A B : ℤ}
    (a_pos : 0 < A) (a_room : A < l.a) (b_pos : 0 < B) (b_room : B < r.b)
    (trade : A * n 0 + ((x.side : ℤ) - y.side) * n t +
      ((x.fifth : ℤ) - y.fifth) * n 4 = B * n 1) : Opposite x y := by
  -- If both entries rise weakly, substitution at l gives a smaller first
  -- coefficient. Rigidity first removes any extra entries, so minimality applies.
  have noRise : ¬ (x.side ≤ y.side ∧ x.fifth ≤ y.fifth) := by
    rintro ⟨hs, hf⟩
    have rep : (l.h : ℤ) = ((l.a : ℤ) - A) * n 0 + ((l.b : ℤ) + B) * n 1 +
        ((y.side : ℤ) - x.side) * n t + ((y.fifth : ℤ) - x.fifth) * n 4 := by
      linear_combination l.left_eq + trade
    have bound := (substitution gl ht (by omega) (by omega) (by omega) (by omega) rep).2.2
    omega
  -- For two weak drops, substitution at r makes both differences zero.
  -- The resulting tie is already excluded by the substitution at l.
  have noDrop : ¬ (y.side ≤ x.side ∧ y.fifth ≤ x.fifth) := by
    rintro ⟨hs, hf⟩
    have rep : (r.h : ℤ) = ((r.a : ℤ) + A) * n 0 + ((r.b : ℤ) - B) * n 1 +
        ((x.side : ℤ) - y.side) * n t + ((x.fifth : ℤ) - y.fifth) * n 4 := by
      linear_combination r.left_eq - trade
    obtain ⟨zs, zf, _⟩ := substitution gr ht (by omega) (by omega) (by omega) (by omega) rep
    exact noRise ⟨by omega, by omega⟩
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> constructor <;> intro h <;> omega

/-- Part (1) on rows i < j with a later row k. The paper takes k = j+1.
The two strict step bounds are on (i,j) and (j,k). -/
theorem forward_of_steps {i j k : Row n} (gi : Geometry i) (gj : Geometry j) (gk : Geometry k)
    {z t : Fin 5} (cols : Columns z t) {x y : Coeff} {f : ℤ}
    (hi : f = aForm i z t x) (hj : f = aForm j z t y) (ha : j.a < i.a)
    (sij : x.second < j.b - i.b) (sjk : y.second < k.b - j.b) : Opposite x y := by
  let A : ℤ := (i.a : ℤ) - j.a
  let B : ℤ := ((j.b : ℤ) + y.second) - ((i.b : ℤ) + x.second)
  have aj := gj.a_pos
  apply opposite_of_trade gi gk (inner_column cols) (A := A) (B := B)
  · dsimp [A]; omega
  · dsimp [A]; omega
  · dsimp [B]; omega
  · dsimp [B]; omega
  · unfold aForm at hi hj
    dsimp [A, B]
    linear_combination hj - hi

/-- For q and v the surviving left-block coefficient is on the first
generator. It occupies the `second` field of the shared three-entry type. -/
def reverseForm (r : Row n) (z t : Fin 5) (c : Coeff) : ℤ :=
  ((r.a : ℤ) + c.second) * n 0 + ((r.b : ℤ) - 1) * n 1 -
    n z + (c.side : ℤ) * n t + (c.fifth : ℤ) * n 4

/-- Part (2) on rows j < k with an earlier i, which may be j-1. The
substitutions now use the first block at i and the second coefficient at k. -/
theorem reverse_of_steps {i j k : Row n} (gi : Geometry i) (gj : Geometry j) (gk : Geometry k)
    {z t : Fin 5} (cols : Columns z t) {x y : Coeff} {f : ℤ}
    (hj : f = reverseForm j z t x) (hk : f = reverseForm k z t y) (hb : j.b < k.b)
    (sij : x.second < i.a - j.a) (sjk : y.second < j.a - k.a) : Opposite x y := by
  let A : ℤ := ((j.a : ℤ) + x.second) - ((k.a : ℤ) + y.second)
  let B : ℤ := (k.b : ℤ) - j.b
  have bj := gj.b_pos
  apply opposite_of_trade gi gk (inner_column cols) (A := A) (B := B)
  · dsimp [A]; omega
  · dsimp [A]; omega
  · dsimp [B]; omega
  · dsimp [B]; omega
  · unfold reverseForm at hj hk
    dsimp [A, B]
    linear_combination hk - hj

/- Recover the strict steps from the very same PF forms. In each case the
three coefficients reconstruct the selected five-coordinate complement. -/
private theorem forward_step (hn : ∀ v, n v ∈ S) {i j : Row n} {z t : Fin 5}
    (cols : Columns z t) {f : ℤ} (gap : ¬ IntMem S f) {c : Coeff}
    (form : f = aForm i z t c) (ha : j.a < i.a) : c.second < j.b - i.b := by
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact StepBounds.step_u (hn := hn) (i := i) (j := j)
      (u := ![0, c.second, 0, c.side, c.fifth]) ha gap (by
        rw [form, i.left_eq]
        simp [aForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)
  · exact StepBounds.step_p (hn := hn) (i := i) (j := j)
      (p := ![0, c.second, c.side, 0, c.fifth]) ha gap (by
        rw [form, i.left_eq]
        simp [aForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)

private theorem reverse_step (hn : ∀ v, n v ∈ S) {i j : Row n} {z t : Fin 5}
    (cols : Columns z t) {f : ℤ} (gap : ¬ IntMem S f) {c : Coeff}
    (form : f = reverseForm j z t c) (hb : i.b < j.b) : c.second < i.a - j.a := by
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact StepBounds.step_q (hn := hn) (i := i) (j := j)
      (q := ![c.second, 0, 0, c.side, c.fifth]) hb gap (by
        rw [form, j.left_eq]
        simp [reverseForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)
  · exact StepBounds.step_v (hn := hn) (i := i) (j := j)
      (v := ![c.second, 0, c.side, 0, c.fifth]) hb gap (by
        rw [form, j.left_eq]
        simp [reverseForm, StepBounds.weight, Fin.sum_univ_succ] <;> ring)

variable {ι : Type*} [LinearOrder ι] {rows : ι → Row n} {z t : Fin 5}

/-- Strict antitonicity for u at (z,t) = (2,3) and p at (3,2). -/
theorem forward_strict (hn : ∀ v, n v ∈ S) (geo : ∀ i, Geometry (rows i))
    (ha : StrictAnti (fun i ↦ (rows i).a)) (cols : Columns z t)
    (c : SharedForms S rows z t) {i j : ι} (hij : i < j) (later : ∃ k, j < k) :
    Opposite (c.coeff i) (c.coeff j) := by
  obtain ⟨k, hjk⟩ := later
  exact forward_of_steps (geo i) (geo j) (geo k) cols (c.form i) (c.form j) (ha hij)
    (forward_step hn (i := rows i) (j := rows j) cols c.gap (c.form i) (ha hij))
    (forward_step hn (i := rows j) (j := rows k) cols c.gap (c.form j) (ha hjk))

/-- Discharge the reversal input to `MixedRules.aBwd` and `MixedRules.aFwd`. -/
theorem sideReversal_of_mixed_rows (hn : ∀ v, n v ∈ S) (geo : ∀ i, Geometry (rows i))
    (ha : StrictAnti (fun i ↦ (rows i).a)) (cols : Columns z t)
    (c : SharedForms S rows z t) : SideReversal c.coeff := by
  intro i j hij later
  have h := forward_strict hn geo ha cols c hij later
  exact ⟨h.rise_iff.mp, h.drop_iff.mp⟩

/-- Strict antitonicity for q at (2,3) and v at (3,2). Only the shared
PF gap and its reverse A-forms are required of this column. -/
theorem reverse_strict (hn : ∀ v, n v ∈ S) (geo : ∀ i, Geometry (rows i))
    (hb : StrictMono (fun i ↦ (rows i).b)) (cols : Columns z t)
    (c : ι → Coeff) {f : ℤ} (gap : ¬ IntMem S f)
    (form : ∀ i, f = reverseForm (rows i) z t (c i)) {j k : ι}
    (hjk : j < k) (earlier : ∃ i, i < j) : Opposite (c j) (c k) := by
  obtain ⟨i, hij⟩ := earlier
  exact reverse_of_steps (geo i) (geo j) (geo k) cols (form j) (form k) (hb hjk)
    (reverse_step hn (i := rows i) (j := rows j) cols gap (form j) (hb hij))
    (reverse_step hn (i := rows j) (j := rows k) cols gap (form k) (hb hjk))

/-- In the reverse-rule interface the first two columns have already been
exchanged. Its A-form is the original reverse A-form with the first two
summands interchanged. -/
theorem swap_aForm (r : Row n) (cols : Columns z t) (c : Coeff) :
    aForm (MixedRules.swapRow r) z t c = reverseForm r z t c := by
  rcases cols with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [aForm, MixedRules.swapRow, MixedRules.swapGenerators, reverseForm] <;> ring

/-- Discharge the dual-order input to the q/v reverse rules while using
minimality of a on the original rows. -/
theorem reverse_sideReversal_of_mixed_rows (hn : ∀ v, n v ∈ S)
    (geo : ∀ i, Geometry (rows i)) (hb : StrictMono (fun i ↦ (rows i).b))
    (cols : Columns z t) (c : SharedForms S (fun i ↦ MixedRules.swapRow (rows i)) z t) :
    SideReversal (ι := ιᵒᵈ) c.coeff := by
  have form (i : ι) : c.f = reverseForm (rows i) z t (c.coeff i) :=
    (c.form i).trans (swap_aForm (rows i) cols (c.coeff i))
  intro k j hjk earlier
  have h := reverse_strict hn geo hb cols c.coeff c.gap form (j := j) (k := k) hjk earlier
  exact ⟨h.drop_iff.mp, h.rise_iff.mp⟩

end Bresinsky.Antitone
