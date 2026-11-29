/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.KoszulComplex
public import Bresinsky.KoszulExponent
public import Bresinsky.GradedTorBasics
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The ordered-variable projective resolution of the residue field

For a polynomial coefficient of total exponent α after adding the wedge
word, the contracting homotopy is the cone at the least vertex of supp α.
The augmentation supplies the missing identity at exponent zero. The
contraction is K-linear; the differentials, augmentation and exactness
are for modules over the polynomial ring.
-/

@[expose] public section
noncomputable section
namespace Bresinsky.Koszul

open CategoryTheory
universe u
variable (K : Type u) [Field K] (e : ℕ)

theorem augK_positive (n : ℕ) (z : Chain K e (n+1)) : augK K (Fin e) z.val = 0 := by
  have hn : ([] : List (Fin e)) ∉ faceSet (Fin e) (n+1) := fun h => by
    have hl := h.2
    simp at hl
  have he := (Finsupp.mem_supported' (RingOf K e) z.val).mp z.property [] hn
  rw [augK_apply, he, map_zero]

theorem boundary_degree_zero (z : Chain K e 0) : polyBoundary K (Fin e) z.val = 0 := by
  apply supported_induction z.property (fun v => polyBoundary K (Fin e) v = 0) (by simp) (fun x y hx hy => by simp [hx,hy])
  rintro w ⟨_,hw⟩ c
  obtain rfl : w = [] := List.length_eq_zero_iff.mp hw
  rw [single_eq_smul_face]; simp only [map_smul, boundary_nil, smul_zero]

/-- Every positive-degree cycle has an explicit preimage obtained by coning. -/
theorem exact_positive (n : ℕ) (z : Chain K e (n+1)) (hz : differential K e n z = 0) :
    ∃ y : Chain K e (n+2), differential K e (n+1) y = z := by
  have hd : polyBoundary K (Fin e) z.val = 0 := congrArg Subtype.val hz
  refine ⟨⟨_, homotopy_mem K z.property⟩, Subtype.ext ?_⟩
  rw [differential_val]
  simpa only [hd, augK_positive K e n z, map_zero, add_zero] using homotopy_identity K z.property

/-- The kernel of augmentation in degree zero is the image from degree one. -/
theorem exact_augmentation (z : Chain K e 0) (hz : augmentation K e z = 0) :
    ∃ y : Chain K e 1, differential K e 0 y = z := by
  have he : augK K (Fin e) z.val = 0 := hz
  refine ⟨⟨_, homotopy_mem K z.property⟩, Subtype.ext ?_⟩
  rw [differential_val]
  simpa only [boundary_degree_zero K e z, he, map_zero, add_zero] using homotopy_identity K z.property

theorem complex_exactAt_succ (n : ℕ) : (complex K e).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ z : Chain K e (n+1), (complex K e).d (n+1) n z = 0 →
    ∃ y : Chain K e (n+2), (complex K e).d (n+2) (n+1) y = z
  simpa only [complex_d, ModuleCat.hom_ofHom] using! exact_positive K e n

theorem augmentationMap_quasiIso : QuasiIso (augmentationMap K e) where
  quasiIsoAt n := by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        change ∀ z : Chain K e 0, (augmentationMap K e).f 0 z = 0 →
          ∃ y : Chain K e 1, (complex K e).d 1 0 y = z
        simpa only [augmentationMap_f_zero, complex_d, ModuleCat.hom_ofHom] using! exact_augmentation K e
      · change Epi ((augmentationMap K e).f 0)
        have hepi : Epi (augmentationHom K e) :=
          (ModuleCat.epi_iff_surjective _).mpr (augmentation_surjective K e)
        simpa only [augmentationMap_f_zero] using! hepi
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact complex_exactAt_succ K e n
      · apply ChainComplex.exactAt_succ_single_obj

/-- The actual free Koszul resolution, augmented at the origin. -/
def resolution : ProjectiveResolution (TorRanks.residueModule K e) where
  complex := complex K e
  projective := chain_projective K e
  π := augmentationMap K e
  quasiIso := augmentationMap_quasiIso K e

/-- The specific comparison to use for weights: the free basis in degree n
of this resolution is `chainBasis K e n`. -/
def actualTorSpaceIsoKoszulHomology (g : Fin e → ℕ) (n : ℕ) :
    TorRanks.actualTorSpace K g n ≅
      (((GradedTorBasics.tensorResolutionComplex K g (resolution K e)).sc n).map
        (ModuleCat.restrictScalars (algebraMap K (RingOf K e)))).homology :=
  GradedTorBasics.actualTorSpaceIsoHomology K g (resolution K e) n

end Bresinsky.Koszul
end
