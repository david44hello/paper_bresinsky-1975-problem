/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CrossGaps
public import Bresinsky.FiveQuadratic
import Mathlib.Tactic.LinearCombination

/-! # The good pseudo-Frobenius numbers in embedding dimension five

Moscariello's argument pairs a pseudo-Frobenius number with its reflection.
For fixed distinct indices i and j, at most one pseudo-Frobenius number
has the form k g_j - g_i. Both orientations of the 20 ordered pairs
therefore account for at most 40 numbers.
-/

@[expose] public noncomputable section

namespace Bresinsky.RFGood

abbrev semigroup (g : Fin 5 → ℕ) := AddSubmonoid.closure (Set.range g)

def Pure (g : Fin 5 → ℕ) (f : ℤ) : Prop :=
  ∃ i j : Fin 5, i ≠ j ∧ ∃ k : ℕ, f + g i = (k : ℤ) * g j

def Good (g : Fin 5 → ℕ) (F f : ℤ) : Prop := Pure g f ∨ Pure g (F-f)

theorem reflected_pf {S : AddSubmonoid ℕ} {F f : ℤ} (gap : ¬ IntMem S F)
    (ha : AlmostSymmetricAt S F) (hf : IsPseudoFrobenius S f) (hne : f ≠ F) :
    IsPseudoFrobenius S (F-f) := by
  rcases ha f hf.1 with ⟨a, hmem, he⟩ | both
  · have hpos : 0 < a := by omega
    have h := hf.2 a hmem hpos
    exact (gap ((show f+(a : ℤ) = F by omega) ▸ h)).elim
  · exact both.2

private theorem ordered_pure_unique (g : Fin 5 → ℕ) (hg : ∀ i, 0 < g i) {f z : ℤ}
    (hf : IsPseudoFrobenius (semigroup g) f) (hz : IsPseudoFrobenius (semigroup g) z)
    (i j : Fin 5) {k l : ℕ} (hkl : k < l) (hk : f + g i = (k : ℤ)*g j)
    (hl : z + g i = (l : ℤ)*g j) : False := by
  let t := (l-k) * g j
  have ht : t ∈ semigroup g := by
    simpa only [t, Nat.nsmul_eq_mul] using
      (semigroup g).nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) (l-k)
  have hp : 0 < t := Nat.mul_pos (by omega) (hg j)
  have eq : f + (t : ℤ) = z := by
    dsimp [t]
    push_cast [Nat.cast_sub hkl.le]
    linear_combination hk - hl
  exact hz.1 (eq ▸ hf.2 t ht hp)

theorem pure_unique (g : Fin 5 → ℕ) (hg : ∀ i, 0 < g i) {f z : ℤ}
    (hf : IsPseudoFrobenius (semigroup g) f) (hz : IsPseudoFrobenius (semigroup g) z)
    (i j : Fin 5) {k l : ℕ} (hk : f + g i = (k : ℤ)*g j)
    (hl : z + g i = (l : ℤ)*g j) : f = z := by
  rcases lt_trichotomy k l with h | rfl | h
  · exact (ordered_pure_unique g hg hf hz i j h hk hl).elim
  · omega
  · exact (ordered_pure_unique g hg hz hf i j h hl hk).elim

abbrev PairIndex := {p : Fin 5 × Fin 5 // p.1 ≠ p.2}

def select (flip : Bool) (F f : ℤ) := if flip then F-f else f

private theorem select_injective (flip : Bool) (F : ℤ) : Function.Injective (select flip F) := by
  cases flip with
  | false => exact fun _ _ h => h
  | true =>
    intro x y h
    change F - x = F - y at h
    omega

theorem good_card_le (g : Fin 5 → ℕ) (hg : ∀ i, 0 < g i) {F : ℤ} (s : Finset ℤ)
    (pf : ∀ f ∈ s, IsPseudoFrobenius (semigroup g) f ∧ IsPseudoFrobenius (semigroup g) (F-f))
    (good : ∀ f ∈ s, Good g F f) : s.card ≤ 40 := by
  classical
  have key (x : ↥s) : ∃ p : Bool × PairIndex, ∃ k : ℕ,
      select p.1 F x.val + g p.2.val.1 = (k : ℤ)*g p.2.val.2 := by
    rcases good x.val x.property with ⟨i,j,hne,k,hk⟩ | ⟨i,j,hne,k,hk⟩
    · exact ⟨(false, ⟨(i,j), hne⟩), k, hk⟩
    · exact ⟨(true, ⟨(i,j), hne⟩), k, hk⟩
  let tag := fun x : ↥s => (key x).choose
  have pf' (t : Bool) (x : ↥s) : IsPseudoFrobenius (semigroup g) (select t F x.val) := by
    cases t
    · exact (pf x.val x.property).1
    · exact (pf x.val x.property).2
  have inj : Function.Injective tag := by
    intro x y he
    obtain ⟨k, hk⟩ := (key x).choose_spec
    obtain ⟨l, hl⟩ := (key y).choose_spec
    change select (tag x).1 F x.val + g (tag x).2.val.1 = (k : ℤ)*g (tag x).2.val.2 at hk
    change select (tag y).1 F y.val + g (tag y).2.val.1 = (l : ℤ)*g (tag y).2.val.2 at hl
    rw [he] at hk
    have eq := pure_unique g hg (pf' (tag y).1 x) (pf' (tag y).1 y)
      (tag y).2.val.1 (tag y).2.val.2 hk hl
    exact Subtype.ext (select_injective (tag y).1 F eq)
  have card : Fintype.card (Bool × PairIndex) = 40 := by decide
  simpa only [Fintype.card_coe, card] using Fintype.card_le_of_injective tag inj

end Bresinsky.RFGood
