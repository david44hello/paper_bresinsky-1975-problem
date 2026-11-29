/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Quotient coordinates on the missing basis indices

The selected basis vectors span the denominator. Restricting coordinates
to its complementary index set presents the quotient. A span-preserving
map has the corresponding row and column submatrix in these quotient bases.
-/

@[expose] public noncomputable section

namespace Bresinsky.CoordinateQuotient

variable {K ι W : Type*} [Field K] [AddCommGroup W] [Module K W]

abbrev Missing (good : ι → Prop) := {i : ι // ¬ good i}

variable (b : Module.Basis ι K W) (good : ι → Prop)

def selectedSpan : Submodule K W := Submodule.span K (b '' {i | good i})

/-- Keep the original coordinates indexed by the missing labels. -/
def restrictCoords : W →ₗ[K] (Missing good →₀ K) :=
  (Finsupp.lsubtypeDomain (R := K) (M := K) {i : ι | ¬ good i}).comp b.repr.toLinearMap

@[simp] theorem restrictCoords_apply (x : W) (i : Missing good) :
    restrictCoords b good x i = b.repr x i.val := rfl

theorem ker_restrictCoords : (restrictCoords b good).ker = selectedSpan b good := by
  classical
  apply le_antisymm
  · intro x hx
    have hz : restrictCoords b good x = 0 := hx
    apply (b.mem_span_image (s := {i | good i})).mpr
    intro i hi
    change good i
    by_contra hbad
    have he := congrArg (fun c : Missing good →₀ K => c ⟨i, hbad⟩) hz
    exact (Finsupp.mem_support_iff.mp hi) (show b.repr x i = 0 from he)
  · intro x hx
    have hs : ((b.repr x).support : Set ι) ⊆ {i | good i} :=
      (b.mem_span_image (s := {i | good i})).mp hx
    change restrictCoords b good x = 0
    apply Finsupp.ext
    intro i
    change b.repr x i.val = 0
    exact Finsupp.notMem_support_iff.mp (fun hi => i.property (hs hi))

theorem restrictCoords_surjective : Function.Surjective (restrictCoords b good) := by
  classical
  intro c
  let v : ι →₀ K := Finsupp.extendDomain (P := fun i => ¬ good i) c
  refine ⟨b.repr.symm v, ?_⟩
  change Finsupp.subtypeDomain (fun i => ¬ good i) (b.repr (b.repr.symm v)) = c
  rw [LinearEquiv.apply_symm_apply]
  exact Finsupp.subtypeDomain_extendDomain c

/-- The quotient class is determined by its missing coordinates. -/
def quotientEquiv : (W ⧸ selectedSpan b good) ≃ₗ[K] (Missing good →₀ K) :=
  (Submodule.quotEquivOfEq (selectedSpan b good) (restrictCoords b good).ker
    (ker_restrictCoords b good).symm).trans
      ((restrictCoords b good).quotKerEquivOfSurjective (restrictCoords_surjective b good))

@[simp] theorem quotientEquiv_mkQ_apply (x : W) (i : Missing good) :
    quotientEquiv b good ((selectedSpan b good).mkQ x) i = b.repr x i.val := by
  simp only [quotientEquiv, LinearEquiv.trans_apply, Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, restrictCoords_apply]

/-- The quotient basis is indexed by precisely the labels outside the selected span. -/
def missingBasis : Module.Basis (Missing good) K (W ⧸ selectedSpan b good) :=
  Module.Basis.ofRepr (quotientEquiv b good)

@[simp] theorem missingBasis_repr_mkQ_apply (x : W) (i : Missing good) :
    (missingBasis b good).repr ((selectedSpan b good).mkQ x) i = b.repr x i.val :=
  quotientEquiv_mkQ_apply b good x i

@[simp] theorem missingBasis_apply (i : Missing good) :
    missingBasis b good i = (selectedSpan b good).mkQ (b i.val) := by
  apply (missingBasis b good).repr.injective
  rw [Module.Basis.repr_self]
  apply Finsupp.ext
  intro j
  rw [missingBasis_repr_mkQ_apply, Module.Basis.repr_self]
  exact (Finsupp.single_apply_left (f := fun a : Missing good => a.val)
    Subtype.val_injective i j (1 : K)).symm

section Map

variable {κ V : Type*} [AddCommGroup V] [Module K V]
variable (e : Module.Basis κ K V) (keep : κ → Prop) (d : W →ₗ[K] V)

/-- The inclusion used by `Submodule.mapQ` can be checked on the selected generators. -/
theorem preserves_iff :
    selectedSpan b good ≤ (selectedSpan e keep).comap d ↔
      ∀ i, good i → d (b i) ∈ selectedSpan e keep := by
  change Submodule.span K (b '' {i | good i}) ≤ (selectedSpan e keep).comap d ↔ _
  rw [Submodule.span_le]
  constructor
  · intro h i hi
    exact h ⟨i, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi

variable (hd : selectedSpan b good ≤ (selectedSpan e keep).comap d)
variable [Fintype ι] [DecidableEq ι] [DecidablePred good] [Finite κ]

/-- The quotient matrix retains entry (J,I) with J a target label and I a source label. -/
theorem toMatrix_mapQ_apply (J : Missing keep) (I : Missing good) :
    LinearMap.toMatrix (missingBasis b good) (missingBasis e keep)
        ((selectedSpan b good).mapQ (selectedSpan e keep) d hd) J I =
      LinearMap.toMatrix b e d J.val I.val := by
  have hm (x : W) : (selectedSpan b good).mapQ (selectedSpan e keep) d hd
      ((selectedSpan b good).mkQ x) = (selectedSpan e keep).mkQ (d x) := by
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply]
  simp only [LinearMap.toMatrix_apply, missingBasis_apply, hm, missingBasis_repr_mkQ_apply]

/-- Matrix form of the entry theorem for rewriting a relative differential. -/
theorem toMatrix_mapQ :
    LinearMap.toMatrix (missingBasis b good) (missingBasis e keep)
        ((selectedSpan b good).mapQ (selectedSpan e keep) d hd) =
      (LinearMap.toMatrix b e d).submatrix (fun J : Missing keep => J.val)
        (fun I : Missing good => I.val) := by
  ext J I
  exact toMatrix_mapQ_apply b good e keep d hd J I

/-- The rank of the missing-index block gives the dimension of the quotient differential's image. -/
theorem finrank_range_mapQ :
    Module.finrank K ((selectedSpan b good).mapQ (selectedSpan e keep) d hd).range =
      ((LinearMap.toMatrix b e d).submatrix (fun J : Missing keep => J.val)
        (fun I : Missing good => I.val)).rank := by
  rw [← toMatrix_mapQ b good e keep d hd]
  rw [Matrix.rank_eq_finrank_range_toLin _ (missingBasis e keep) (missingBasis b good),
    Matrix.toLin_toMatrix]

end Map

end Bresinsky.CoordinateQuotient
