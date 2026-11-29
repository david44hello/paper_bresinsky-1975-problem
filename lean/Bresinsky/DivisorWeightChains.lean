/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.TensorMonomials
public import Bresinsky.DivisorHomology
import Bresinsky.KoszulSimplex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Sort

/-! # Homogeneous Koszul words and squarefree divisor chains

The grading parameter `k` counts letters. Thus `k = n+1` gives divisor
chain degree `n`, and `k = 0` retains the augmentation term.
-/

@[expose] public noncomputable section

namespace Bresinsky.DivisorWeightChains

open DivisorHomology (cubeWord vertexSet)

def encode (w : List (Fin 8)) : Homology.Word := w.map Fin.val

private def vertex (a : ℕ) : Fin 8 := ⟨a % 8, Nat.mod_lt _ (by decide)⟩
private def decode (s : Homology.Word) := s.map vertex

private theorem decode_encode (w : List (Fin 8)) : decode (encode w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg₂ List.cons (Fin.ext (Nat.mod_eq_of_lt i.isLt)) ih

private theorem encode_decode {s : Homology.Word} (hg : s.Sublist cubeWord) :
    encode (decode s) = s := by
  have bound : ∀ a ∈ s, a < 8 := fun a ha =>
    List.mem_range.mp (show a ∈ List.range 8 from hg.subset ha)
  clear hg
  induction s with
  | nil => rfl
  | cons a s ih =>
    exact congrArg₂ List.cons (Nat.mod_eq_of_lt (bound a (by simp)))
      (ih (fun b hb => bound b (List.mem_cons_of_mem _ hb)))

private theorem cube_increasing : cubeWord.Pairwise (· < ·) := by decide

private theorem encode_sublist {w : List (Fin 8)} (hw : w.Pairwise (· < ·)) :
    (encode w).Sublist cubeWord := by
  have increasing : (encode w).Pairwise (· < ·) := List.pairwise_map.mpr hw
  have subset : encode w ⊆ cubeWord := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (show i.val ∈ List.range 8 from List.mem_range.mpr i.isLt)
  exact List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    (List.subperm_of_subset increasing.nodup subset)
    (increasing.imp Nat.le_of_lt) (cube_increasing.imp Nat.le_of_lt)

theorem vertexSet_encode (w : List (Fin 8)) : vertexSet (encode w) = w.toFinset := by
  ext i
  simp only [vertexSet, encode, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨j, hj, he⟩
    exact (show j = i from Fin.ext he) ▸ hj
  · exact fun hi => ⟨i, hi, rfl⟩

/-- Divisibility of an increasing word is exactly existence of a unique
monomial exponent making its total weight equal to h. -/
theorem divisorFace_iff_existsUnique_residual (m h : ℕ) (w : List (Fin 8))
    (hw : w.Pairwise (· < ·)) :
    Cone.DivisorFace m h (vertexSet (encode w)) ↔
      ∃! s : MonomialBasis.degrees (gen m), WeightProjection.weight (gen m) (s, w) = h := by
  rw [vertexSet_encode]
  change (∃ a ∈ H8 m, (∑ i ∈ w.toFinset, gen m i) + a = h) ↔
    ∃! s : MonomialBasis.degrees (gen m), s.val + (w.map (gen m)).sum = h
  rw [List.sum_toFinset (gen m) hw.nodup]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨⟨a, ha⟩, by change a + (w.map (gen m)).sum = h; omega, ?_⟩
    intro b hb
    apply Subtype.ext
    change b.val = a
    omega
  · rintro ⟨s, he, _⟩
    exact ⟨s.val, s.property, by simpa only [Nat.add_comm] using he⟩

theorem residual_val {m h : ℕ} {s : MonomialBasis.degrees (gen m)} {w : List (Fin 8)}
    (hw : WeightProjection.weight (gen m) (s, w) = h) :
    s.val = h - (w.map (gen m)).sum := by
  change s.val + (w.map (gen m)).sum = h at hw
  omega

abbrev indexSet (m h k : ℕ) : Set (WeightProjection.Index (gen m)) :=
  TensorMonomials.indices (gen m) k ∩ {b | WeightProjection.weight (gen m) b = h}

def word {m : ℕ} (b : WeightProjection.Index (gen m)) : Homology.Word := encode b.2

/-- Length-indexed divisor words, including the empty face when h belongs to H8. -/
def divisorWords (m h k : ℕ) : Set Homology.Word :=
  {s | s.Sublist cubeWord ∧ s.length = k ∧ Cone.DivisorFace m h (vertexSet s)}

theorem empty_mem_iff (m h : ℕ) : [] ∈ divisorWords m h 0 ↔ h ∈ H8 m := by
  have hv : vertexSet [] = ∅ := by ext i; simp [vertexSet]
  simp [divisorWords, hv, Cone.DivisorFace]

theorem divisorWords_succ (m h n : ℕ) :
    divisorWords m h (n+1) = DivisorHomology.faceWords m h n := rfl

theorem word_injOn (m h k : ℕ) : Set.InjOn (word (m := m)) (indexSet m h k) := by
  rintro ⟨s, w⟩ hs ⟨t, v⟩ ht he
  have hv : w = v := (show Function.LeftInverse decode encode from decode_encode).injective he
  subst v
  have hst : s = t := Subtype.ext ((residual_val hs.2).trans (residual_val ht.2).symm)
  subst t
  rfl

theorem word_image (m h k : ℕ) : (word (m := m)) '' indexSet m h k = divisorWords m h k := by
  ext s
  constructor
  · rintro ⟨⟨a, w⟩, ⟨⟨hw, hl⟩, ha⟩, rfl⟩
    apply And.intro (encode_sublist hw)
    refine ⟨by simpa only [word, encode, List.length_map] using hl, ?_⟩
    apply (divisorFace_iff_existsUnique_residual m h w hw).mpr
    refine ⟨a, ha, fun b hb => Subtype.ext ?_⟩
    exact (residual_val hb).trans (residual_val ha).symm
  · rintro ⟨hg, hl, hd⟩
    let w := decode s
    have he : encode w = s := encode_decode hg
    have hw : w.Pairwise (· < ·) := by
      have hs : (encode w).Pairwise (· < ·) := by rw [he]; exact cube_increasing.sublist hg
      change (w.map Fin.val).Pairwise (fun a b : ℕ => a < b) at hs
      rw [List.pairwise_map] at hs
      exact hs
    have hdiv : Cone.DivisorFace m h (vertexSet (encode w)) := by rw [he]; exact hd
    obtain ⟨a, ha, _⟩ := (divisorFace_iff_existsUnique_residual m h w hw).mp hdiv
    exact ⟨(a, w), ⟨⟨hw, by simpa only [w, decode, List.length_map] using hl⟩, ha⟩, he⟩

/-- A legal divisor basis word identifies a unique expanded monomial-word index. -/
theorem faceWord_iff_existsUnique (m h n : ℕ) (s : Homology.Word) :
    s ∈ DivisorHomology.faceWords m h n ↔
      ∃! b : WeightProjection.Index (gen m), b ∈ indexSet m h (n+1) ∧ word b = s := by
  rw [← divisorWords_succ, ← word_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, ⟨hb, rfl⟩, fun c hc => word_injOn m h (n+1) hc.1 hb hc.2⟩
  · rintro ⟨b, hb, _⟩
    exact ⟨b, hb.1, hb.2⟩

/-- The bijection of basis indices in all lengths. -/
def indexEquiv (m h k : ℕ) : ↥(indexSet m h k) ≃ ↥(divisorWords m h k) := by
  let f : ↥(indexSet m h k) → ↥(divisorWords m h k) := fun b =>
    ⟨word b.val, (word_image m h k) ▸ Set.mem_image_of_mem (word (m := m)) b.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    exact Subtype.ext (word_injOn m h k a.property b.property (congrArg Subtype.val he))
  · intro s
    have hs : s.val ∈ (word (m := m)) '' indexSet m h k := by
      rw [word_image]
      exact s.property
    obtain ⟨b, hb, he⟩ := hs
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩

variable (K : Type*) [Field K]

/-- Homogeneous subspace in the expanded tensor coordinates. -/
abbrev expanded (m h k : ℕ) : Submodule K (WeightProjection.Chains K (gen m)) :=
  Finsupp.supported K K (indexSet m h k)

/-- Inside the expanded tensor term these are precisely the chains fixed by
the weight-h projection. -/
theorem mem_expanded_iff (m h k : ℕ) (x : WeightProjection.Chains K (gen m)) :
    x ∈ expanded K m h k ↔ x ∈ TensorMonomials.supported K (gen m) k ∧
      WeightProjection.project K (gen m) h x = x := by
  change ((x.support : Set _) ⊆ indexSet m h k) ↔
    ((x.support : Set _) ⊆ TensorMonomials.indices (gen m) k) ∧ _
  constructor
  · intro hx
    refine ⟨fun _ hb => (hx hb).1, ?_⟩
    ext b
    by_cases he : WeightProjection.weight (gen m) b = h
    · simp [WeightProjection.project_apply, he]
    · have hz : x b = 0 := by
        by_contra nz
        exact he ((hx (Finsupp.mem_support_iff.mpr nz)).2)
      simp [WeightProjection.project_apply, he, hz]
  · rintro ⟨hw, hp⟩ b hb
    refine ⟨hw hb, ?_⟩
    change WeightProjection.weight (gen m) b = h
    by_contra he
    have hz : WeightProjection.project K (gen m) h x b = 0 := by
      simp [WeightProjection.project_apply, he]
    exact (Finsupp.mem_support_iff.mp hb)
      ((congrArg (fun y : WeightProjection.Chains K (gen m) => y b) hp).symm.trans hz)

def augmentedChains (m h k : ℕ) : Submodule K (Homology.Ambient K) :=
  Submodule.span K (Homology.simplex K '' divisorWords m h k)

theorem augmentedChains_succ (m h n : ℕ) :
    augmentedChains K m h (n+1) = DivisorHomology.chains K m h n := rfl

/-- Forget the exponent and replace each vertex by its natural-number index. -/
def forget (m : ℕ) : WeightProjection.Chains K (gen m) →ₗ[K] Homology.Ambient K :=
  Finsupp.lmapDomain K K (word (m := m))

@[simp] theorem forget_basis (m : ℕ) (b : WeightProjection.Index (gen m)) :
    forget K m (WeightProjection.basisWord K (gen m) b) = Homology.simplex K (word b) := by
  simp [forget, WeightProjection.basisWord, Homology.simplex]

theorem map_forget (m h k : ℕ) :
    (expanded K m h k).map (forget K m) = augmentedChains K m h k := by
  rw [expanded, forget, Finsupp.lmapDomain_supported, word_image, Finsupp.supported_eq_span_single]
    <;> rfl

/-- Restrict the exponent-forgetting map to the homogeneous chain group. -/
def restrictForget (m h k : ℕ) :
    expanded K m h k →ₗ[K] augmentedChains K m h k :=
  ((forget K m).comp (expanded K m h k).subtype).codRestrict _ fun x =>
    (map_forget K m h k) ▸ (show forget K m x.val ∈ (expanded K m h k).map (forget K m)
      from ⟨x.val, x.property, rfl⟩)

/-- Linear equivalence in every length, including length zero. -/
def augmentedEquiv (m h k : ℕ) : expanded K m h k ≃ₗ[K] augmentedChains K m h k := by
  apply LinearEquiv.ofBijective (restrictForget K m h k)
  constructor
  · intro x y he
    have he' : forget K m x.val = forget K m y.val := congrArg Subtype.val he
    have hd : Disjoint (expanded K m h k) (LinearMap.ker (forget K m)) :=
      Finsupp.lmapDomain_disjoint_ker K K word (fun _ hx _ hy hxy => word_injOn m h k hx hy hxy)
    have hm : x.val - y.val ∈ expanded K m h k ⊓ LinearMap.ker (forget K m) :=
      ⟨(expanded K m h k).sub_mem x.property y.property, by
        change forget K m (x.val - y.val) = 0
        rw [map_sub, he', sub_self]⟩
    exact Subtype.ext (sub_eq_zero.mp (show x.val - y.val = 0 from disjoint_iff_inf_le.mp hd hm))
  · rintro ⟨y, hy⟩
    have hm : y ∈ (expanded K m h k).map (forget K m) := (map_forget K m h k).ge hy
    obtain ⟨x, hx, he⟩ := hm
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

@[simp] theorem augmentedEquiv_val (m h k : ℕ) (x : expanded K m h k) :
    (augmentedEquiv K m h k x).val = forget K m x.val := rfl

/-- Koszul length n+1 is divisor chain degree n. -/
def chainEquiv (m h n : ℕ) : expanded K m h (n+1) ≃ₗ[K] DivisorHomology.chains K m h n :=
  augmentedEquiv K m h (n+1)

@[simp] theorem chainEquiv_val (m h n : ℕ) (x : expanded K m h (n+1)) :
    (chainEquiv K m h n x).val = forget K m x.val := rfl

theorem chainEquiv_basis (m h n : ℕ) (b : indexSet m h (n+1)) :
    (chainEquiv K m h n ⟨WeightProjection.basisWord K (gen m) b.val,
      Finsupp.single_mem_supported K 1 b.property⟩).val = Homology.simplex K (word b.val) :=
  forget_basis K m b.val

private theorem boundary_basis (m : ℕ) (b : WeightProjection.Index (gen m)) :
    WeightProjection.boundary K (gen m) (WeightProjection.basisWord K (gen m) b) =
      Koszul.alternate (fun i v => WeightProjection.basisWord K (gen m)
        (b.1 + MonomialBasis.generator (gen m) i, v)) b.2 := by
  simp [WeightProjection.boundary, WeightProjection.basisWord]

/-- Compare the two recursions: taking the tail contributes with sign +,
while prefixing a deletion of the tail contributes with sign -. -/
private theorem boundaryWord_encode (w : List (Fin 8)) :
    Homology.boundaryWord K (encode w) =
      Koszul.alternate (fun _ v => Homology.simplex K (encode v)) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change Homology.simplex K (encode w) -
        Koszul.prefix K i.val (Homology.boundaryWord K (encode w)) =
      Homology.simplex K (encode w) -
        Koszul.alternate (fun _ v => Homology.simplex K (encode (i :: v))) w
    rw [ih, Koszul.map_alternate_linear]
    apply congrArg (fun t => Homology.simplex K (encode w) - t)
    apply Koszul.alternate_congr
    intro j v _
    exact Koszul.prefix_face i.val (encode v)

theorem boundary_simplex_encode (w : List (Fin 8)) :
    Homology.boundary K (Homology.simplex K (encode w)) =
      Koszul.alternate (fun _ v => Homology.simplex K (encode v)) w := by
  change Finsupp.linearCombination K (Homology.boundaryWord K) (Finsupp.single (encode w) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  exact boundaryWord_encode K w

/-- The ambient word map commutes with signed deletion, before restricting
to a single weight or length. -/
theorem forget_boundary (m : ℕ) :
    (forget K m).comp (WeightProjection.boundary K (gen m)) =
      (Homology.boundary K).comp (forget K m) := by
  apply Finsupp.lhom_ext
  intro b a
  have he : Finsupp.single b a = a • WeightProjection.basisWord K (gen m) b := by
    simp [WeightProjection.basisWord, Finsupp.smul_single]
  rw [he]
  simp only [LinearMap.comp_apply, map_smul]
  apply congrArg (fun y : Homology.Ambient K => a • y)
  calc
    _ = Koszul.alternate (fun _ v => Homology.simplex K (encode v)) b.2 := by
      rw [boundary_basis, Koszul.map_alternate_linear]
      apply Koszul.alternate_congr
      intro i v _
      exact forget_basis K m _
    _ = Homology.boundary K (Homology.simplex K (word b)) := (boundary_simplex_encode K b.2).symm
    _ = _ := by rw [forget_basis]

theorem boundary_mem (m h k : ℕ) {x : WeightProjection.Chains K (gen m)}
    (hx : x ∈ expanded K m h (k+1)) :
    WeightProjection.boundary K (gen m) x ∈ expanded K m h k := by
  suffices inc : expanded K m h (k+1) ≤
      (expanded K m h k).comap (WeightProjection.boundary K (gen m)) from inc hx
  rw [show expanded K m h (k+1) = _ from Finsupp.supported_eq_span_single K (indexSet m h (k+1))]
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  change WeightProjection.boundary K (gen m) (WeightProjection.basisWord K (gen m) b) ∈
    expanded K m h k
  rw [boundary_basis]
  apply Koszul.alternate_mem
  intro i v hd
  have hv : (b.1 + MonomialBasis.generator (gen m) i, v) ∈ indexSet m h k :=
    ⟨⟨hb.1.1.sublist hd.sublist, Nat.add_right_cancel (hd.length_eq.trans hb.1.2)⟩,
      (WeightProjection.delete_weight (gen m) b.1 hd).trans hb.2⟩
  exact Finsupp.single_mem_supported K (1 : K) hv

def differential (m h k : ℕ) : expanded K m h (k+1) →ₗ[K] expanded K m h k :=
  ((WeightProjection.boundary K (gen m)).comp (expanded K m h (k+1)).subtype).codRestrict _
    (fun x => boundary_mem K m h k x.property)

theorem augmentedEquiv_boundary (m h k : ℕ) (x : expanded K m h (k+1)) :
    (augmentedEquiv K m h k (differential K m h k x)).val =
      Homology.boundary K (augmentedEquiv K m h (k+1) x).val :=
  LinearMap.congr_fun (forget_boundary K m) x.val

theorem divisor_boundary_mem (m h k : ℕ) {y : Homology.Ambient K}
    (hy : y ∈ augmentedChains K m h (k+1)) :
    Homology.boundary K y ∈ augmentedChains K m h k := by
  obtain ⟨x, hx⟩ := (augmentedEquiv K m h (k+1)).surjective ⟨y, hy⟩
  have he : (augmentedEquiv K m h (k+1) x).val = y := congrArg Subtype.val hx
  rw [← he, ← augmentedEquiv_boundary K m h k x]
  exact (augmentedEquiv K m h k (differential K m h k x)).property

def divisorDifferential (m h k : ℕ) : augmentedChains K m h (k+1) →ₗ[K] augmentedChains K m h k :=
  ((Homology.boundary K).comp (augmentedChains K m h (k+1)).subtype).codRestrict _
    (fun y => divisor_boundary_mem K m h k y.property)

/-- The commuting square of maps between the homogeneous and divisor chain groups. -/
theorem differential_square (m h k : ℕ) :
    (augmentedEquiv K m h k).toLinearMap.comp (differential K m h k) =
      (divisorDifferential K m h k).comp (augmentedEquiv K m h (k+1)).toLinearMap := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (augmentedEquiv_boundary K m h k x)

theorem chainEquiv_boundary (m h n : ℕ) (x : expanded K m h (n+2)) :
    (chainEquiv K m h n (differential K m h (n+1) x)).val =
      Homology.boundary K (chainEquiv K m h (n+1) x).val :=
  augmentedEquiv_boundary K m h (n+1) x

/-- In particular a vertex maps with coefficient +1 to the empty face. -/
theorem singleton_augmentation (m : ℕ) (s : MonomialBasis.degrees (gen m)) (i : Fin 8) :
    forget K m (WeightProjection.boundary K (gen m)
      (WeightProjection.basisWord K (gen m) (s, [i]))) = Homology.simplex K [] := by
  rw [boundary_basis]
  simp [Koszul.alternate, word, encode]

/-- The comparison also commutes with the differential on the original tensor term. -/
theorem forget_expand_differential (m k : ℕ) (x : TensorMonomials.Term K (gen m) (k+1)) :
    forget K m (TensorMonomials.expand K (gen m) k
      (TensorMonomials.differential K (gen m) k x)) =
      Homology.boundary K (forget K m (TensorMonomials.expand K (gen m) (k+1) x)) := by
  have hd := LinearMap.congr_fun (TensorMonomials.expand_differential K (gen m) k) x
  exact (congrArg (forget K m) hd).trans
    (LinearMap.congr_fun (forget_boundary K m) (TensorMonomials.expand K (gen m) (k+1) x))

end Bresinsky.DivisorWeightChains
