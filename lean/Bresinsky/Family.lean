/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.CubeSymmetry
public import Bresinsky.Gluing
public import Bresinsky.Atoms
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-! # The iterated family in focused Theorem 1.1

The index r counts gluings, so the embedding dimension is 8+r. At each
step the new generator has index zero. Old indices move to successors.
-/

@[expose] public section
namespace Bresinsky

def familyMinimum (m r : ℕ) := 2^r * base m
def gluingFactor (m r : ℕ) := 2 * familyMinimum m r + 2*m+1

def gluedFamily (m : ℕ) : ℕ → AddSubmonoid ℕ
  | 0 => H8 m
  | r+1 => oddGluing (gluedFamily m r) (gluingFactor m r)

def gluedGen (m : ℕ) : (r : ℕ) → Fin (8+r) → ℕ
  | 0 => gen m
  | r+1 => Fin.cons (gluingFactor m r) (fun i ↦ 2 * gluedGen m r i)

def familyFrobenius (m : ℕ) : ℕ → ℤ
  | 0 => cubeF m
  | r+1 => 2 * familyFrobenius m r + gluingFactor m r

theorem familyMinimum_succ (m r : ℕ) : familyMinimum m (r+1) = 2 * familyMinimum m r := by
  simp only [familyMinimum, pow_succ]; ring

theorem gluingFactor_zero (m : ℕ) : gluingFactor m 0 = 2*base m+2*m+1 := by
  simp [gluingFactor, familyMinimum]

theorem gluingFactor_succ (m r : ℕ) :
    gluingFactor m (r+1) = 2 * familyMinimum m r + gluingFactor m r := by
  simp only [gluingFactor, familyMinimum_succ]; ring

theorem gluingFactor_odd (m r : ℕ) : Odd (gluingFactor m r) :=
  ⟨familyMinimum m r + m, by unfold gluingFactor; omega⟩

private theorem H8_minimum {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {x ∈ H8 m | 0 < x} (base m) := by
  refine ⟨⟨gen_mem m 0, (gen_window hm 0).1⟩, ?_⟩
  rintro x ⟨hx, hpos⟩
  obtain ⟨L,r,p,q,hr,hp,hq,rfl⟩ := mem_iff_box.mp hx
  cases L with
  | zero =>
    have : r = 0 ∧ p = 0 ∧ q = 0 := by omega
    rcases this with ⟨rfl,rfl,rfl⟩
    simp [boxValue] at hpos
  | succ L =>
    simp only [boxValue, Nat.succ_mul]; omega

/-- The factor for every gluing splits into two positive members of its
input semigroup. Its recurrence uses the actual least positive member. -/
theorem family_minimum_split {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    IsLeast {x ∈ gluedFamily m r | 0 < x} (familyMinimum m r) ∧
    ∃ x ∈ gluedFamily m r, ∃ y ∈ gluedFamily m r,
      0 < x ∧ 0 < y ∧ gluingFactor m r = x+y := by
  induction r with
  | zero =>
    refine ⟨by simpa [familyMinimum, gluedFamily] using H8_minimum hm,
      gen m 1, gen_mem m 1, gen m 2, gen_mem m 2, ?_, ?_, ?_⟩
    · have hw := gen_window hm 1; omega
    · have hw := gen_window hm 2; omega
    · rw [gluingFactor_zero]; change _ = (base m+m) + (base m+m+1); omega
  | succ r ih =>
    obtain ⟨hleast, x,hx,y,hy,hxp,hyp,hs⟩ := ih
    have hd : gluingFactor m r ∈ gluedFamily m r := hs ▸ (gluedFamily m r).add_mem hx hy
    have hmin := hleast.1.1
    have hpos := hleast.1.2
    have hdpos : 0 < gluingFactor m r := by omega
    have hdouble := oddGluing_double_mem (gluingFactor m r) hmin
    have hnew := oddGluing_self_mem (gluedFamily m r) (gluingFactor m r)
    rw [familyMinimum_succ]
    refine ⟨⟨⟨hdouble, by omega⟩, ?_⟩, _, hdouble, _, hnew, by omega, hdpos, gluingFactor_succ m r⟩
    rintro n ⟨hn, hnpos⟩
    rcases (oddGluing_mem_iff hd).mp hn with ⟨b, hb, rfl⟩ | ⟨b,hb,rfl⟩
    · have := hleast.2 (show b ∈ {x ∈ gluedFamily m r | 0 < x} from ⟨hb, by omega⟩)
      omega
    · unfold gluingFactor; omega

theorem family_atoms {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    atoms (gluedFamily m r) = Set.range (gluedGen m r) := by
  induction r with
  | zero => exact cube_atoms hm
  | succ r ih =>
    rw [gluedFamily, oddGluing_atoms (gluingFactor_odd m r) (family_minimum_split hm r).2,
      ih, gluedGen, Fin.range_cons, ← Set.range_comp]
    rfl

theorem gluedGen_injective {m : ℕ} (hm : 2 ≤ m) (r : ℕ) : Function.Injective (gluedGen m r) := by
  induction r with
  | zero => exact (gen_strictMono hm).injective
  | succ r ih =>
    apply Fin.cons_injective_of_injective
    · rintro ⟨i, hi⟩
      obtain ⟨t, ht⟩ := gluingFactor_odd m r
      change 2 * gluedGen m r i = gluingFactor m r at hi
      omega
    · intro i j he
      apply ih
      change 2 * gluedGen m r i = 2 * gluedGen m r j at he
      omega

theorem gluedGen_positive {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (i : Fin (8+r)) :
    0 < gluedGen m r i := by
  have h : gluedGen m r i ∈ atoms (gluedFamily m r) := by
    rw [family_atoms hm]; exact Set.mem_range_self i
  exact Nat.pos_of_ne_zero h.2.1

theorem gluingFactor_mem {m : ℕ} (hm : 2 ≤ m) (r : ℕ) : gluingFactor m r ∈ gluedFamily m r := by
  obtain ⟨x,hx,y,hy,_,_,he⟩ := (family_minimum_split hm r).2
  exact he ▸ (gluedFamily m r).add_mem hx hy

theorem gluingFactor_sum_atoms {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ∃ x ∈ atoms (gluedFamily m r), ∃ y ∈ atoms (gluedFamily m r), gluingFactor m r = x+y := by
  cases r with
  | zero =>
    rw [family_atoms hm]
    refine ⟨gen m 1, Set.mem_range_self 1, gen m 2, Set.mem_range_self 2, ?_⟩
    rw [gluingFactor_zero]; change _ = (base m+m) + (base m+m+1); omega
  | succ r =>
    obtain h := (family_minimum_split hm r).1
    have hatom : familyMinimum m r ∈ atoms (gluedFamily m r) := by
      refine ⟨h.1.1, Nat.ne_of_gt h.1.2, ?_⟩
      intro x hx y hy he
      by_contra! hn
      have hx' := h.2 (show x ∈ {n ∈ gluedFamily m r | 0 < n} from ⟨hx, by omega⟩)
      omega
    exact ⟨_, (oddGluing_double_atom_iff (gluingFactor_odd m r) (family_minimum_split hm r).2 _).mpr hatom,
      _, oddGluing_self_atom (gluingFactor_mem hm r) (gluingFactor_odd m r), gluingFactor_succ m r⟩

theorem family_edim {m : ℕ} (hm : 2 ≤ m) (r : ℕ) : (atoms (gluedFamily m r)).ncard = 8+r := by
  induction r with
  | zero => exact (H8_numerical_edim_eight hm).2
  | succ r ih =>
    have hfin : (atoms (gluedFamily m r)).Finite := by
      rw [family_atoms hm]; exact Set.finite_range _
    rw [gluedFamily, oddGluing_atoms_ncard (gluingFactor_odd m r) (family_minimum_split hm r).2 hfin,
      ih]; omega

theorem family_symmetric {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    SymmetricAt (gluedFamily m r) (familyFrobenius m r) := by
  induction r with
  | zero => exact H8_symmetricAt hm
  | succ r ih =>
    obtain ⟨x,hx,y,hy,_,_,h⟩ := (family_minimum_split hm r).2
    exact oddGluing_signedSymmetricAt (h ▸ (gluedFamily m r).add_mem hx hy) (gluingFactor_odd m r) ih

theorem family_cofinite {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    {x : ℕ | x ∉ gluedFamily m r}.Finite := by
  refine (Finset.range ((familyFrobenius m r).toNat+1)).finite_toSet.subset fun x hx ↦
    Finset.mem_range.mpr ?_
  have hn : (x : ℤ) ∉ integerImage (gluedFamily m r) := fun h ↦ hx (mem_integerImage_natCast.mp h)
  have hh := (family_symmetric hm r).greatest_gap.2 hn
  omega

theorem family_generates {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    AddSubmonoid.closure (Set.range (gluedGen m r)) = gluedFamily m r := by
  rw [← family_atoms hm, closure_atoms]

theorem family_numerical_symmetric_edim {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    {x : ℕ | x ∉ gluedFamily m r}.Finite ∧
    (atoms (gluedFamily m r)).ncard = 8+r ∧
    SymmetricAt (gluedFamily m r) (familyFrobenius m r) ∧ semigroupType (gluedFamily m r) = 1 :=
  ⟨family_cofinite hm r, family_edim hm r, family_symmetric hm r, (family_symmetric hm r).type_eq_one⟩

end Bresinsky
