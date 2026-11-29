/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The five-position obstruction in Proposition U5t2

The paper takes six elements of one color and uses the first five positions,
numbered here from 0 to 4. The sixth element ensures that the backward rule
applies even when its last index is 4. After restricting the rules to these
positions, the contradiction uses only the order on the coordinates.
-/

@[expose] public section

namespace Bresinsky

section OrderFive

variable {α : Type*} [LinearOrder α]

/-- The A-Bwd and A-Fwd comparisons from the first coordinate to the second.
The paper supplies both `OrderFiveRules U P` and `OrderFiveRules P U`. -/
structure OrderFiveRules (X Y : Fin 5 → α) : Prop where
  backward_of_drop (r i j : Fin 5) : r ≤ i → i < j → X j < X i → Y r < X i
  forward_of_rise (i j k : Fin 5) : i < j → j < k → X i < X j → Y k < X j

/-- If an earlier opposite coordinate bounds `X i` from above, a drop at
`(i, j)` would violate the backward rule. Injectivity rules out a tie. -/
private theorem rise_of_cross_le {X Y : Fin 5 → α}
    (hX : Function.Injective X) (xy : OrderFiveRules X Y) (r i j : Fin 5)
    (hri : r ≤ i) (hij : i < j) (hbound : X i ≤ Y r) : X i < X j := by
  rcases lt_or_gt_of_ne (hX.ne hij.ne) with hrise | hdrop
  · exact hrise
  · exact (not_lt_of_ge hbound (xy.backward_of_drop r i j hri hij hdrop)).elim

/-- A rise in one coordinate forces a rise on each later pair in the other. -/
private theorem rise_forces_future_rise {X Y : Fin 5 → α}
    (hY : Function.Injective Y) (xy : OrderFiveRules X Y) (yx : OrderFiveRules Y X)
    (i j k l : Fin 5) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hrise : X i < X j) : Y k < Y l :=
  rise_of_cross_le hY yx j k l hjk.le hkl (xy.forward_of_rise i j k hij hjk hrise).le

/-- The oriented case of the six-line argument, starting with a rise in `U`. -/
private theorem false_of_initial_rise {U P : Fin 5 → α}
    (hU : Function.Injective U) (hP : Function.Injective P)
    (up : OrderFiveRules U P) (pu : OrderFiveRules P U) (hu01 : U 0 < U 1) : False := by
  have h01 : (0 : Fin 5) < 1 := by decide
  have h12 : (1 : Fin 5) < 2 := by decide
  have h23 : (2 : Fin 5) < 3 := by decide
  have h34 : (3 : Fin 5) < 4 := by decide

  -- Line 2. The initial rise forces two consecutive rises in P.
  have hp23 := rise_forces_future_rise hP up pu 0 1 2 3 h01 h12 h23 hu01
  have hp34 := rise_forces_future_rise hP up pu 0 1 3 4 h01 (by omega) h34 hu01

  -- Line 3. Two forward comparisons give U 4 < P 3 < U 1.
  have hp3u1 := up.forward_of_rise 0 1 3 h01 (by omega) hu01
  have hu4p3 := pu.forward_of_rise 2 3 4 h23 h34 hp23
  have hu41 := lt_trans hu4p3 hp3u1

  -- Line 4. The resulting drop bounds P 1, so P must rise from 1 to 2.
  have hp1u1 := up.backward_of_drop 1 1 4 le_rfl (by omega) hu41
  have hp12 := rise_of_cross_le hP pu 1 1 2 le_rfl h12 hp1u1.le

  -- Line 5. We now have U 3 < P 2 < P 3 < P 4.
  have hu3p2 := pu.forward_of_rise 1 2 3 h12 h23 hp12
  have hu3p4 := lt_trans hu3p2 (lt_trans hp23 hp34)

  -- Line 6. A rise from U 0 to U 3 would reverse the last bound.
  have h03 : (0 : Fin 5) < 3 := by omega
  have hu30 : U 3 < U 0 := by
    rcases lt_or_gt_of_ne (hU.ne h03.ne) with hrise | hdrop
    · exact (not_lt_of_ge hu3p4.le (up.forward_of_rise 0 3 4 h03 h34 hrise)).elim
    · exact hdrop
  have hp0u0 := up.backward_of_drop 0 0 3 le_rfl h03 hu30
  have hp01 := rise_of_cross_le hP pu 0 0 1 le_rfl h01 hp0u0.le
  have hu23 := rise_forces_future_rise hU pu up 0 1 2 3 h01 h12 h23 hp01
  exact not_lt_of_ge hu3p4.le (up.forward_of_rise 2 3 4 h23 h34 hu23)

/-- Two injective sequences on five positions cannot satisfy both directions
of the cross-comparison rules in Proposition U5t2. -/
theorem orderFive_obstruction {U P : Fin 5 → α}
    (hU : Function.Injective U) (hP : Function.Injective P)
    (up : OrderFiveRules U P) (pu : OrderFiveRules P U) : False := by
  have h01 : (0 : Fin 5) < 1 := by decide
  rcases lt_or_gt_of_ne (hU.ne h01.ne) with hu01 | hu10
  · exact false_of_initial_rise hU hP up pu hu01
  · -- Line 1. A drop in U prevents a co-drop in P. Exchange the coordinates.
    have hp0u0 := up.backward_of_drop 0 0 1 le_rfl h01 hu10
    have hp01 := rise_of_cross_le hP pu 0 0 1 le_rfl h01 hp0u0.le
    exact false_of_initial_rise hP hU pu up hp01

end OrderFive

/-- Counting step of Proposition U5t2. A palette of size `t` gives `t^2`
ordered pairs. Each fiber is counted inside the given finite set `s`. -/
theorem card_le_five_mul_sq_of_pair_fibers {α β : Type*} [DecidableEq β]
    (s : Finset α) (palette : Finset β) (color : α → β × β)
    (hcolor : ∀ x ∈ s, color x ∈ palette.product palette)
    (hfiber : ∀ c ∈ palette.product palette, (s.filter (fun x => color x = c)).card ≤ 5) :
    s.card ≤ 5 * palette.card ^ 2 := by
  simpa only [Finset.product_eq_sprod, Finset.card_product, pow_two] using
    (Finset.card_le_mul_card_image_of_maps_to (f := color) hcolor 5 hfiber)

end Bresinsky
