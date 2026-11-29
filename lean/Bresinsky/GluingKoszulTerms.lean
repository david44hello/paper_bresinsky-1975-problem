/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.DivisorGluing
public import Bresinsky.TensorMonomials
public import Mathlib.LinearAlgebra.Basis.Prod

/-! # Monomial and word coordinates of an odd-glued Koszul tensor term

The parity bit records the coefficient exponent. Independently, vertex zero
is either absent from the increasing word or is its first letter.
-/

@[expose] public noncomputable section

namespace Bresinsky.GluingKoszulTerms

open MonomialBasis (degrees generator)
open DivisorGluing (generators)
open Koszul (Face)
open scoped TensorProduct

universe u
variable {e : ℕ} (g : Fin e → ℕ) (d : ℕ)

theorem new_mem : d ∈ degrees (generators g d) :=
  AddSubmonoid.subset_closure ⟨0, rfl⟩

theorem double_mem {x : ℕ} (hx : x ∈ degrees g) : 2 * x ∈ degrees (generators g d) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact AddSubmonoid.subset_closure ⟨i.succ, Fin.cons_succ ..⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Nat.mul_add]
    exact (degrees (generators g d)).add_mem ha hb

theorem degrees_glued : degrees (generators g d) = oddGluing (degrees g) d := by
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact oddGluing_self_mem _ _
    | succ i =>
      change generators g d i.succ ∈ oddGluing (degrees g) d
      rw [show generators g d i.succ = 2 * g i from Fin.cons_succ ..]
      exact oddGluing_double_mem (S := degrees g) d (x := g i)
        (AddSubmonoid.subset_closure ⟨i, rfl⟩)
  · rintro _ ⟨x, hx, k, rfl⟩
    apply (degrees (generators g d)).add_mem (double_mem g d hx)
    simpa only [Nat.nsmul_eq_mul] using (degrees (generators g d)).nsmul_mem (new_mem g d) k

/-- False gives the even exponent, true the translate by the new odd generator. -/
def exponent : Bool → degrees g → degrees (generators g d)
  | false, s => ⟨2 * (s : ℕ), double_mem g d s.property⟩
  | true, s => ⟨d + 2 * (s : ℕ), (degrees _).add_mem (new_mem g d) (double_mem g d s.property)⟩

def exponentEquiv (hd : d ∈ degrees g) (ho : Odd d) :
    (Bool × degrees g) ≃ degrees (generators g d) :=
  Equiv.ofBijective (fun p ↦ exponent g d p.1 p.2) ⟨by
    rintro ⟨p, s⟩ ⟨q, t⟩ he
    have h := congrArg (fun z : degrees (generators g d) ↦ (z : ℕ)) he
    obtain ⟨j, hj⟩ := ho
    cases p <;> cases q <;> dsimp only [exponent] at h
    · have hst : (s : ℕ) = (t : ℕ) := by omega
      exact Prod.ext rfl (Subtype.ext hst)
    · omega
    · omega
    · have hst : (s : ℕ) = (t : ℕ) := by omega
      exact Prod.ext rfl (Subtype.ext hst), by
    intro b
    have hb : (b : ℕ) ∈ oddGluing (degrees g) d := (degrees_glued g d).le b.property
    rcases (oddGluing_mem_iff hd).mp hb with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · exact ⟨(false, ⟨s, hs⟩), Subtype.ext he.symm⟩
    · exact ⟨(true, ⟨s, hs⟩), Subtype.ext he.symm⟩⟩

@[simp] theorem exponentEquiv_apply (hd : d ∈ degrees g) (ho : Odd d) (p : Bool) (s : degrees g) :
    exponentEquiv g d hd ho (p, s) = exponent g d p s := rfl

@[simp] theorem exponentEquiv_symm_apply (hd : d ∈ degrees g) (ho : Odd d) (p : Bool) (s : degrees g) :
    (exponentEquiv g d hd ho).symm (exponent g d p s) = (p, s) :=
  (exponentEquiv g d hd ho).symm_apply_apply (p, s)

theorem even_add_new (s : degrees g) :
    exponent g d false s + generator (generators g d) 0 = exponent g d true s := by
  apply Subtype.ext
  change 2 * (s : ℕ) + d = d + 2 * (s : ℕ)
  omega

theorem odd_add_new (hd : d ∈ degrees g) (s : degrees g) :
    exponent g d true s + generator (generators g d) 0 =
      exponent g d false (s + ⟨d, hd⟩) := by
  apply Subtype.ext
  change d + 2 * (s : ℕ) + d = 2 * ((s : ℕ) + d)
  omega

theorem add_old (p : Bool) (s : degrees g) (i : Fin e) :
    exponent g d p s + generator (generators g d) i.succ =
      exponent g d p (s + generator g i) := by
  have hi : generators g d i.succ = 2 * g i := Fin.cons_succ ..
  cases p <;> apply Subtype.ext
  · change 2 * (s : ℕ) + generators g d i.succ = 2 * ((s : ℕ) + g i)
    rw [hi]
    omega
  · change d + 2 * (s : ℕ) + generators g d i.succ = d + 2 * ((s : ℕ) + g i)
    rw [hi]
    omega

section Words

theorem sorted_lift_iff (w : List (Fin e)) :
    (w.map Fin.succ).Pairwise (· < ·) ↔ w.Pairwise (· < ·) := by
  simp only [List.pairwise_map, Fin.succ_lt_succ_iff]

theorem positive_lift (w : List (Fin e)) :
    ∀ i ∈ w.map Fin.succ, (0 : Fin (e+1)) < i := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact Fin.succ_pos j

def liftFace {k : ℕ} (w : Face e k) : Face (e+1) k :=
  ⟨w.val.map Fin.succ, (sorted_lift_iff _).mpr w.property.1, by simpa using w.property.2⟩

def prefixFace {k : ℕ} (w : Face e k) : Face (e+1) (k+1) :=
  ⟨0 :: w.val.map Fin.succ,
    List.pairwise_cons.mpr ⟨positive_lift _, (sorted_lift_iff _).mpr w.property.1⟩,
    by simp [w.property.2]⟩

theorem lift_injective : Function.Injective (List.map (@Fin.succ e)) := by
  intro x
  induction x with
  | nil => intro y he; cases y <;> simp_all
  | cons i x ih =>
    intro y he
    cases y with
    | nil => simp at he
    | cons j y =>
      obtain ⟨hij, hxy⟩ := List.cons.inj he
      exact congrArg₂ List.cons (Fin.succ_injective _ hij) (ih hxy)

theorem lift_of_no_zero (w : List (Fin (e+1))) (hz : 0 ∉ w) :
    ∃ v : List (Fin e), w = v.map Fin.succ := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    obtain ⟨v, hv⟩ := ih (fun h ↦ hz (List.mem_cons_of_mem _ h))
    cases i using Fin.cases with
    | zero => exact (hz (by simp)).elim
    | succ j => exact ⟨j :: v, congrArg (List.cons j.succ) hv⟩

theorem lift_ne_prefix {k : ℕ} (v : Face e (k+1)) (w : Face e k) :
    liftFace v ≠ prefixFace w := by
  intro he
  have hz : (0 : Fin (e+1)) ∈ (liftFace v).val := by
    rw [he]
    exact List.mem_cons_self
  exact (lt_irrefl (0 : Fin (e+1))) (positive_lift v.val 0 hz)

def wordEquivSucc (e k : ℕ) : (Face e (k+1) ⊕ Face e k) ≃ Face (e+1) (k+1) :=
  Equiv.ofBijective (Sum.elim liftFace prefixFace) ⟨by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (Subtype.ext (lift_injective (congrArg Subtype.val he)))
    · exact (lift_ne_prefix a b he).elim
    · exact (lift_ne_prefix b a he.symm).elim
    · have hv := congrArg Subtype.val he
      exact congrArg Sum.inr (Subtype.ext (lift_injective (List.cons.inj hv).2)), by
    rintro ⟨w, hs, hlen⟩
    cases w with
    | nil => simp at hlen
    | cons i w =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
      obtain ⟨v, hv⟩ := lift_of_no_zero w (fun hz ↦ (not_lt_of_ge (Fin.zero_le i)) (hhead 0 hz))
      subst w
      have hsort := (sorted_lift_iff v).mp htail
      have hlen' : v.length = k := by simpa using hlen
      cases i using Fin.cases with
      | zero => exact ⟨Sum.inr ⟨v, hsort, hlen'⟩, rfl⟩
      | succ j =>
        have hsort' : (j :: v).Pairwise (· < ·) := (sorted_lift_iff _).mp hs
        exact ⟨Sum.inl ⟨j :: v, hsort', by simp [hlen']⟩, rfl⟩⟩

/-- In degree zero there is only the empty word and no prefixed summand. -/
def wordEquivZero (e : ℕ) : Face e 0 ≃ Face (e+1) 0 :=
  Equiv.ofBijective liftFace ⟨fun _ _ he ↦ Subtype.ext (lift_injective (congrArg Subtype.val he)), by
    rintro ⟨w, _, hw⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.mp hw
    exact ⟨⟨[], by simp [Koszul.faceSet]⟩, rfl⟩⟩

def WordCases (e : ℕ) : ℕ → Type
  | 0 => Face e 0
  | k+1 => Face e (k+1) ⊕ Face e k

def wordEquiv (e : ℕ) : (k : ℕ) → WordCases e k ≃ Face (e+1) k
  | 0 => wordEquivZero e
  | k+1 => wordEquivSucc e k

@[simp] theorem wordEquiv_old {k : ℕ} (w : Face e (k+1)) :
    wordEquiv e (k+1) (Sum.inl w) = liftFace w := rfl

@[simp] theorem wordEquiv_prefixed {k : ℕ} (w : Face e k) :
    wordEquiv e (k+1) (Sum.inr w) = prefixFace w := rfl

end Words

/-- Package a coefficient exponent and legal word in the index used by
`TensorMonomials.basis` and `TensorMonomials.expand_differential_basis`. -/
def tensorIndex {r k : ℕ} {f : Fin r → ℕ} (s : degrees f) (w : Face r k) :
    TensorMonomials.indices f k := ⟨(s, w.val), w.property⟩

@[simp] theorem tensorIndex_val {r k : ℕ} {f : Fin r → ℕ} (s : degrees f) (w : Face r k) :
    (tensorIndex s w).val = (s, w.val) := rfl

def tensorIndexEquiv {r : ℕ} (f : Fin r → ℕ) (k : ℕ) :
    (degrees f × Face r k) ≃ ↥(TensorMonomials.indices f k) where
  toFun p := tensorIndex p.1 p.2
  invFun b := (b.val.1, ⟨b.val.2, b.property⟩)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

abbrev SplitIndex (g : Fin e → ℕ) (k : ℕ) := (Bool × degrees g) × WordCases e k

def indexEquiv (hd : d ∈ degrees g) (ho : Odd d) (k : ℕ) :
    SplitIndex g k ≃ ↥(TensorMonomials.indices (generators g d) k) :=
  ((exponentEquiv g d hd ho).prodCongr (wordEquiv e k)).trans (tensorIndexEquiv _ k)

@[simp] theorem indexEquiv_apply (hd : d ∈ degrees g) (ho : Odd d) (k : ℕ)
    (p : Bool) (s : degrees g) (w : WordCases e k) :
    indexEquiv g d hd ho k ((p, s), w) = tensorIndex (exponent g d p s) (wordEquiv e k w) := rfl

variable (K : Type u) [Field K]

/-- Actual tensor term in four families of coordinates, or two in degree zero. -/
def termEquiv (hd : d ∈ degrees g) (ho : Odd d) (k : ℕ) :
    TensorMonomials.Term K (generators g d) k ≃ₗ[K] (SplitIndex g k →₀ K) :=
  (TensorMonomials.basis K (generators g d) k).repr.trans
    (Finsupp.domLCongr (indexEquiv g d hd ho k).symm)

theorem termEquiv_basis (hd : d ∈ degrees g) (ho : Odd d) (k : ℕ) (b : SplitIndex g k) :
    termEquiv g d K hd ho k
      (TensorMonomials.basis K _ k (indexEquiv g d hd ho k b)) = Finsupp.single b 1 := by
  classical
  simp only [termEquiv, LinearEquiv.trans_apply, Module.Basis.repr_self, Finsupp.domLCongr_single,
    Equiv.symm_apply_apply]

def copyIndexEquiv (k : ℕ) : ((Bool × degrees g) × Face e k) ≃
    (↥(TensorMonomials.indices g k) ⊕ ↥(TensorMonomials.indices g k)) where
  toFun
    | ((false, s), w) => Sum.inl (tensorIndex s w)
    | ((true, s), w) => Sum.inr (tensorIndex s w)
  invFun
    | Sum.inl b => ((false, b.val.1), ⟨b.val.2, b.property⟩)
    | Sum.inr b => ((true, b.val.1), ⟨b.val.2, b.property⟩)
  left_inv := by rintro ⟨⟨p, s⟩, w⟩; cases p <;> rfl
  right_inv := by rintro (⟨⟨s, w⟩, hw⟩ | ⟨⟨s, w⟩, hw⟩) <;> rfl

abbrev Copies (k : ℕ) := TensorMonomials.Term K g k × TensorMonomials.Term K g k

def copiesEquiv (k : ℕ) : (((Bool × degrees g) × Face e k) →₀ K) ≃ₗ[K] Copies g K k :=
  (Finsupp.domLCongr (copyIndexEquiv g k)).trans
    (((TensorMonomials.basis K g k).prod (TensorMonomials.basis K g k)).repr.symm)

def zeroTermEquiv (hd : d ∈ degrees g) (ho : Odd d) :
    TensorMonomials.Term K (generators g d) 0 ≃ₗ[K] Copies g K 0 :=
  (termEquiv g d K hd ho 0).trans (copiesEquiv g K 0)

/-- First the unprefixed pair, then the prefixed pair. Within each pair
the even coefficient comes first. All four factors are old tensor terms. -/
def succTermEquiv (hd : d ∈ degrees g) (ho : Odd d) (k : ℕ) :
    TensorMonomials.Term K (generators g d) (k+1) ≃ₗ[K] Copies g K (k+1) × Copies g K k :=
  (termEquiv g d K hd ho (k+1)).trans
    ((Finsupp.domLCongr (Equiv.prodSumDistrib (Bool × degrees g) (Face e (k+1)) (Face e k))).trans
      ((Finsupp.sumFinsuppLEquivProdFinsupp K).trans
        ((copiesEquiv g K (k+1)).prodCongr (copiesEquiv g K k))))

theorem X_zero_even (s : degrees g) :
    (MvPolynomial.X (0 : Fin (e+1)) : Koszul.RingOf K (e+1)) •
        MonomialBasis.basis K _ (exponent g d false s) =
      MonomialBasis.basis K _ (exponent g d true s) := by
  rw [MonomialBasis.X_smul_basis, even_add_new]

theorem X_zero_odd (hd : d ∈ degrees g) (s : degrees g) :
    (MvPolynomial.X (0 : Fin (e+1)) : Koszul.RingOf K (e+1)) •
        MonomialBasis.basis K _ (exponent g d true s) =
      MonomialBasis.basis K _ (exponent g d false (s + ⟨d, hd⟩)) := by
  rw [MonomialBasis.X_smul_basis, odd_add_new g d hd]

/-- Scalar action on an actual tensor basis vector, for either kind of word. -/
theorem X_basis {r k : ℕ} (f : Fin r → ℕ) (i : Fin r) (s : degrees f) (w : Face r k) :
    (MvPolynomial.X i : Koszul.RingOf K r) • TensorMonomials.basis K f k (tensorIndex s w) =
      TensorMonomials.basis K f k (tensorIndex (s + generator f i) w) := by
  unfold tensorIndex
  rw [TensorMonomials.basis_tmul, TensorProduct.smul_tmul', MonomialBasis.X_smul_basis,
    TensorMonomials.basis_tmul]

theorem expand_X_zero_even {k : ℕ} (s : degrees g) (w : Face (e+1) k) :
    TensorMonomials.expand K (generators g d) k ((MvPolynomial.X (0 : Fin (e+1)) : Koszul.RingOf K (e+1)) •
      TensorMonomials.basis K _ k (tensorIndex (exponent g d false s) w)) =
      WeightProjection.basisWord K _ (exponent g d true s, w.val) := by
  simp only [X_basis, even_add_new, TensorMonomials.expand_basis, tensorIndex_val]

theorem expand_X_zero_odd {k : ℕ} (hd : d ∈ degrees g) (s : degrees g) (w : Face (e+1) k) :
    TensorMonomials.expand K (generators g d) k ((MvPolynomial.X (0 : Fin (e+1)) : Koszul.RingOf K (e+1)) •
      TensorMonomials.basis K _ k (tensorIndex (exponent g d true s) w)) =
      WeightProjection.basisWord K _ (exponent g d false (s + ⟨d, hd⟩), w.val) := by
  simp only [X_basis, odd_add_new g d hd, TensorMonomials.expand_basis, tensorIndex_val]

/-- In split coordinates the new variable preserves the old word and old
exponent on the even copy, and translates by d on the odd copy. -/
theorem X_zero_split (hd : d ∈ degrees g) (ho : Odd d) (k : ℕ) (p : Bool) (s : degrees g)
    (w : WordCases e k) :
    termEquiv g d K hd ho k ((MvPolynomial.X (0 : Fin (e+1)) : Koszul.RingOf K (e+1)) •
      TensorMonomials.basis K _ k (indexEquiv g d hd ho k ((p, s), w))) =
      Finsupp.single ((Bool.not p, if p = true then s + ⟨d, hd⟩ else s), w) 1 := by
  rw [indexEquiv_apply g d hd ho k p s w,
    X_basis K (generators g d) 0 (exponent g d p s) (wordEquiv e k w)]
  cases p with
  | false =>
    rw [even_add_new, show Bool.not false = true from rfl, if_neg (by decide : false ≠ true)]
    simpa only [indexEquiv_apply] using termEquiv_basis g d K hd ho k ((true, s), w)
  | true =>
    rw [odd_add_new g d hd, show Bool.not true = false from rfl, if_pos (rfl : true = true)]
    simpa only [indexEquiv_apply] using termEquiv_basis g d K hd ho k ((false, s + ⟨d, hd⟩), w)

/-- Relabeling every old vertex by its successor keeps each deletion in
the same position in the alternating sum. -/
theorem alternate_lift {A : Type*} [AddCommGroup A]
    (f : Fin (e+1) → List (Fin (e+1)) → A) (w : List (Fin e)) :
    Koszul.alternate f (w.map Fin.succ) =
      Koszul.alternate (fun i v ↦ f i.succ (v.map Fin.succ)) w := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    exact congrArg (fun b ↦ f i.succ (w.map Fin.succ) - b) (ih (fun j v ↦ f j (i.succ :: v)))

theorem expand_differential_old (k : ℕ) (p : Bool) (s : degrees g) (w : Face e (k+1)) :
    TensorMonomials.expand K (generators g d) k (TensorMonomials.differential K _ k
      (TensorMonomials.basis K _ (k+1) (tensorIndex (exponent g d p s) (liftFace w)))) =
      Koszul.alternate (fun i v ↦ WeightProjection.basisWord K _ (exponent g d p (s + generator g i),
        v.map Fin.succ)) w.val := by
  unfold tensorIndex
  rw [TensorMonomials.expand_differential_basis, show (liftFace w).val = w.val.map Fin.succ from rfl,
    alternate_lift]
  simp only [add_old]

/-- Deleting the new head has positive sign. The old deletions have their
original order and appear with one additional minus sign. -/
theorem expand_differential_prefix (k : ℕ) (p : Bool) (s : degrees g) (w : Face e k) :
    TensorMonomials.expand K (generators g d) k (TensorMonomials.differential K _ k
      (TensorMonomials.basis K _ (k+1) (tensorIndex (exponent g d p s) (prefixFace w)))) =
      WeightProjection.basisWord K _ (exponent g d p s + generator (generators g d) 0, w.val.map Fin.succ) -
        Koszul.alternate (fun i v ↦ WeightProjection.basisWord K _ (exponent g d p (s + generator g i),
          0 :: v.map Fin.succ)) w.val := by
  unfold tensorIndex
  rw [TensorMonomials.expand_differential_basis,
    show (prefixFace w).val = 0 :: w.val.map Fin.succ from rfl, Koszul.alternate, alternate_lift]
  simp only [add_old]

end Bresinsky.GluingKoszulTerms
