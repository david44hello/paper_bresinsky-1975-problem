/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CubeGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Residue pairs for the Frobenius symmetry proof

Normalize the horizontal weight to p*m + q*(m+1), with 0 ≤ q < m.
Moving (p,q) by (−m−1,m) keeps its weight. In regime I the full box
has either all first bits or all second bits set. In regime II every
layer bit is set. The resulting membership tests are linear intervals.
-/

@[expose] public section
namespace Bresinsky.CubeCover

private def Ip (m j p q : ℤ) : Prop :=
  j ≤ p ∧ p ≤ m+2+j ∧ 0 ≤ q ∧ q ≤ m+1 ∧ q ≤ p ∧ p ≤ q+m

private def Iq (m j p q : ℤ) : Prop :=
  j ≤ q ∧ q ≤ m+2+j ∧ 0 ≤ p ∧ p ≤ m ∧ p ≤ q ∧ q ≤ p+m+1

private def II (m r p q : ℤ) : Prop :=
  0 ≤ p ∧ p ≤ r ∧ r-m ≤ p ∧ p ≤ m ∧
  0 ≤ q ∧ q ≤ r ∧ r-m-1 ≤ q ∧ q ≤ m-1

private theorem intervals {m j p q : ℤ} (hm : 2 ≤ m) (hj : 0 ≤ j) (hjm : j < m)
    (hq : 0 ≤ q) (hqm : q < m)
    (lower : -2 ≤ p+q-j) (upper : p+q-j ≤ 2*m+4)
    (edge4 : p+q-j = 2*m+4 → m+q ≤ j+2) :
    Ip m j p q ∨
    Ip m j (p-(m+1)) (q+m) ∨
    Iq m j p q ∨
    Iq m j (p-(m+1)) (q+m) ∨
    Iq m j (p-2*(m+1)) (q+2*m) ∨
    II m j p q ∨
    II m (m+j) (p+(m+1)) q ∨
    II m (j+1) (p-2*(m+1)) (q-2) ∨
    II m (j+1) (p-3*(m+1)) (q+m-2) ∨
    II m (m+j+1) (p-(m+1)) (q-2) := by
  by_cases hneg : p < 0
  · iterate 6 right
    left
    unfold II
    omega
  by_cases h0 : p ≤ m
  · by_cases hjp : j ≤ max p q
    · by_cases hpq : q ≤ p
      · left
        unfold Ip
        omega
      · iterate 2 right
        left
        unfold Iq
        omega
    · iterate 5 right
      left
      unfold II
      omega
  by_cases h1 : p ≤ 2*m+1
  · by_cases hqj : q ≤ j+2
    · by_cases hpq : q ≤ p-(m+1)+1
      · iterate 3 right
        left
        unfold Iq
        omega
      · left
        unfold Ip
        omega
    · by_cases hpj : p-(m+1) ≤ j
      · left
        unfold Ip
        omega
      · iterate 9 right
        unfold II
        omega
  by_cases h2 : p ≤ 3*m+2
  · by_cases hq2 : 2 ≤ q
    · iterate 7 right
      left
      unfold II
      omega
    · by_cases he : q = 0 ∧ p = 3*m+2
      · iterate 4 right
        left
        unfold Iq
        omega
      · iterate 1 right
        left
        unfold Ip
        omega
  · iterate 8 right
    left
    unfold II
    omega

private def a (m : ℤ) := m*(m+1)*(2*m+3)
private def d (m : ℤ) := 2*(m+1)^2
private def F (m : ℤ) := 4*m^4+12*m^3+11*m^2+m-1
private def raw (m r p q : ℤ) := r*d m + p*m + q*(m+1)
def value (m L r p q : ℤ) := L*(m*(m+1)*(2*m+3)) + r*(2*(m+1)^2) + p*m + q*(m+1)

def Fits (L r p q : ℤ) : Prop := 0 ≤ r ∧ r ≤ L ∧ 0 ≤ p ∧ p ≤ L ∧ 0 ≤ q ∧ q ≤ L

private def Paired (m z : ℤ) : Prop :=
  ∃ L r p q L' r' p' q' t : ℤ, Fits L r p q ∧ Fits L' r' p' q' ∧
    value m L r p q + value m L' r' p' q' = F m + a m ∧
    value m L r p q = z + t * a m

private theorem paired_Ip {m j p q : ℤ} (hj : 0 ≤ j) (hjm : j < m)
    (h : Ip m j p q) : Paired m (raw m j p q) := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  refine ⟨p,j,p,q, 2*m+1-p,m-1-j,2*m+1-p,m+1-q,p, ?_, ?_, ?_, ?_⟩ <;>
    first | (unfold Fits; omega) | (unfold value F a; ring) | (unfold value raw d a; ring)

private theorem paired_Iq {m j p q : ℤ} (hj : 0 ≤ j) (hjm : j < m)
    (h : Iq m j p q) : Paired m (raw m j p q) := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  refine ⟨q,j,p,q, 2*m+1-q,m-1-j,m-p,2*m+1-q,q, ?_, ?_, ?_, ?_⟩ <;>
    first | (unfold Fits; omega) | (unfold value F a; ring) | (unfold value raw d a; ring)

private theorem paired_II {m r p q : ℤ} (h : II m r p q) : Paired m (raw m r p q) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  refine ⟨r,r,p,q, 2*m-r,2*m-r,m-p,m-1-q,r, ?_, ?_, ?_, ?_⟩ <;>
    first | (unfold Fits; omega) | (unfold value F a; ring) | (unfold value raw d a; ring)

private theorem transport {m x y : ℤ} (n : ℤ) (h : Paired m x)
    (he : x = y+n*a m) : Paired m y := by
  obtain ⟨L,r,p,q,L',r',p',q',t,hb,hb',hs,hw⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,t+n,hb,hb',hs,by rw [hw, he]; ring⟩

private theorem normalized {m j p q : ℤ} (hm : 2 ≤ m) (hj : 0 ≤ j) (hjm : j < m)
    (hq : 0 ≤ q) (hqm : q < m)
    (hslo : -2*m ≤ (p+q-j)*m+(q-j)) (hshi : (p+q-j)*m+(q-j) ≤ 2*m^2+3*m+2) :
    Paired m (raw m j p q) := by
  have lower : -2 ≤ p+q-j := by
    by_contra! h
    nlinarith only [hslo, hqm, hj,
      mul_nonneg (show 0 ≤ -3-(p+q-j) by omega) (show 0 ≤ m by omega)]
  have upper : p+q-j ≤ 2*m+4 := by
    by_contra! h
    nlinarith only [hshi,hq,hjm,hm,
      mul_nonneg (show 0 ≤ p+q-j-(2*m+5) by omega) (show 0 ≤ m by omega)]
  have he4 (h : p+q-j = 2*m+4) : m+q ≤ j+2 := by rw [h] at hshi; nlinarith only [hshi]
  rcases intervals hm hj hjm hq hqm lower upper he4 with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · apply transport 0 (paired_Ip hj hjm h0)
    unfold raw a d; ring
  · apply transport 0 (paired_Ip hj hjm h1)
    unfold raw a d; ring
  · apply transport 0 (paired_Iq hj hjm h2)
    unfold raw a d; ring
  · apply transport 0 (paired_Iq hj hjm h3)
    unfold raw a d; ring
  · apply transport 0 (paired_Iq hj hjm h4)
    unfold raw a d; ring
  · apply transport 0 (paired_II h5)
    unfold raw a d; ring
  · apply transport 1 (paired_II h6)
    unfold raw a d; ring
  · apply transport 0 (paired_II h7)
    unfold raw a d; ring
  · apply transport 0 (paired_II h8)
    unfold raw a d; ring
  · apply transport 1 (paired_II h9)
    unfold raw a d; ring

theorem residue_boxes (m z : ℤ) (hm : 2 ≤ m) :
    ∃ L r p q L' r' p' q' t : ℤ, Fits L r p q ∧ Fits L' r' p' q' ∧
      value m L r p q + value m L' r' p' q' =
        (4*m^4+12*m^3+11*m^2+m-1) + m*(m+1)*(2*m+3) ∧
      value m L r p q = z+t*(m*(m+1)*(2*m+3)) := by
  change Paired m z
  let A := (m+1)*(2*m+3)
  have hA : 0 < A := by dsimp [A]; positivity
  have hm' : 0 < m := by omega
  let u := (z+2*m) % (m*A)
  let j := u / A
  let s := u % A - 2*m
  let w := s+j*(m+1)
  let q := w%m
  let p := w/m-q
  have hu := Int.emod_nonneg (z+2*m) (ne_of_gt (mul_pos hm' hA))
  have hub := Int.emod_lt_of_pos (z+2*m) (mul_pos hm' hA)
  have hj : 0 ≤ j := Int.ediv_nonneg hu hA.le
  have hjm : j < m := (Int.ediv_lt_iff_lt_mul hA).mpr hub
  have hq : 0 ≤ q := Int.emod_nonneg _ (ne_of_gt hm')
  have hqm : q < m := Int.emod_lt_of_pos _ hm'
  have hs : s = (p+q-j)*m+(q-j) := by
    have hdiv := Int.emod_add_mul_ediv w m
    dsimp only [w] at hdiv
    dsimp only [p,q,w]; nlinarith only [hdiv]
  have hslo : -2*m ≤ s := by have := Int.emod_nonneg u (ne_of_gt hA); dsimp [s]; omega
  have hshi : s ≤ 2*m^2+3*m+2 := by
    have := Int.emod_lt_of_pos u hA
    dsimp only [s,A] at *; nlinarith only [this]
  apply transport (-( (z+2*m) / (m*A))) (normalized hm hj hjm hq hqm (hs ▸ hslo) (hs ▸ hshi))
  have h1 : u + m*A*((z+2*m)/(m*A)) = z+2*m := Int.emod_add_mul_ediv _ _
  have h2 : s+2*m+A*j = u := by
    have := Int.emod_add_mul_ediv u A
    dsimp only [s,j]; linarith only [this]
  have ha : a m = m*A := by dsimp [a,A]; ring
  have hd : d m = A-(m+1) := by dsimp [d,A]; ring
  unfold raw; rw [hd,ha]
  nlinarith only [hs,h1,h2]

end Bresinsky.CubeCover
