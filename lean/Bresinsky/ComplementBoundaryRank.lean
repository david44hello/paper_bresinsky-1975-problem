/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Bresinsky.ComplementOrientation
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rank of boundary matrices on complementary face families

Columns index source faces and rows index target faces. Complement sends
source labels to dual target labels and target labels to dual source labels.
The two families may carry arbitrary finite labelings, including empty ones.
-/

@[expose] public section

namespace Bresinsky.ComplementBoundaryRank

open ComplementOrientation (boundaryCoeff boundaryCoeff_transpose orientation orientation_square)

variable {e : ℕ} {ι κ ι' κ' : Type*}

section Matrices

variable (R : Type*) [CommRing R]

/-- Boundary entries restricted to the indicated source and target families. -/
def boundaryMatrix (src : ι → Finset (Fin e)) (dst : κ → Finset (Fin e)) : Matrix κ ι R :=
  Matrix.of fun j i => boundaryCoeff R (src i) (dst j)

@[simp] theorem boundaryMatrix_apply (src : ι → Finset (Fin e)) (dst : κ → Finset (Fin e))
    (j : κ) (i : ι) : boundaryMatrix R src dst j i = boundaryCoeff R (src i) (dst j) := rfl

def signDiagonal [DecidableEq ι] (faces : ι → Finset (Fin e)) : Matrix ι ι R :=
  Matrix.diagonal fun i => orientation R (faces i)

theorem signDiagonal_mul_self [Fintype ι] [DecidableEq ι] (faces : ι → Finset (Fin e)) :
    signDiagonal R faces * signDiagonal R faces = 1 := by
  simp only [signDiagonal, Matrix.diagonal_mul_diagonal, orientation_square, Matrix.diagonal_one]

theorem isUnit_signDiagonal [Fintype ι] [DecidableEq ι] (faces : ι → Finset (Fin e)) :
    IsUnit (signDiagonal R faces) :=
  ⟨⟨signDiagonal R faces, signDiagonal R faces, signDiagonal_mul_self R faces,
    signDiagonal_mul_self R faces⟩, rfl⟩

/-- After transposition, reindex the dual matrix back onto the original labels.
The target orientation multiplies the original rows and the source orientation
multiplies the reindexed columns. -/
theorem signed_transpose_reindex [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (src : ι → Finset (Fin e)) (dst : κ → Finset (Fin e))
    (dualSrc : ι' → Finset (Fin e)) (dualDst : κ' → Finset (Fin e))
    (srcCompl : ι ≃ κ') (dstCompl : κ ≃ ι')
    (hs : ∀ i, dualDst (srcCompl i) = (src i)ᶜ)
    (ht : ∀ j, dualSrc (dstCompl j) = (dst j)ᶜ) :
    signDiagonal R dst * boundaryMatrix R src dst =
      Matrix.reindex dstCompl.symm srcCompl.symm (boundaryMatrix R dualSrc dualDst).transpose *
        signDiagonal R src := by
  ext j i
  simp only [signDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_apply, Matrix.transpose_apply, boundaryMatrix_apply, hs, ht]
  exact (boundaryCoeff_transpose R (src i) (dst j)).trans (mul_comm _ _)

end Matrices

variable (K : Type*) [Field K]

/-- Complementary boundary blocks have equal rank over any field. -/
theorem rank_eq_of_complement [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (src : ι → Finset (Fin e)) (dst : κ → Finset (Fin e))
    (dualSrc : ι' → Finset (Fin e)) (dualDst : κ' → Finset (Fin e))
    (srcCompl : ι ≃ κ') (dstCompl : κ ≃ ι')
    (hs : ∀ i, dualDst (srcCompl i) = (src i)ᶜ)
    (ht : ∀ j, dualSrc (dstCompl j) = (dst j)ᶜ) :
    (boundaryMatrix K src dst).rank = (boundaryMatrix K dualSrc dualDst).rank := by
  classical
  let N := Matrix.reindex dstCompl.symm srcCompl.symm (boundaryMatrix K dualSrc dualDst).transpose
  have hrow := (Matrix.isUnit_iff_isUnit_det (signDiagonal K dst)).mp (isUnit_signDiagonal K dst)
  have hcol := (Matrix.isUnit_iff_isUnit_det (signDiagonal K src)).mp (isUnit_signDiagonal K src)
  calc
    (boundaryMatrix K src dst).rank = (signDiagonal K dst * boundaryMatrix K src dst).rank :=
      (Matrix.rank_mul_eq_right_of_isUnit_det _ _ hrow).symm
    _ = (N * signDiagonal K src).rank :=
      congrArg (fun M : Matrix κ ι K => M.rank)
        (signed_transpose_reindex K src dst dualSrc dualDst srcCompl dstCompl hs ht)
    _ = N.rank := Matrix.rank_mul_eq_left_of_isUnit_det _ _ hcol
    _ = (boundaryMatrix K dualSrc dualDst).transpose.rank :=
      Matrix.rank_reindex dstCompl.symm srcCompl.symm _
    _ = (boundaryMatrix K dualSrc dualDst).rank := Matrix.rank_transpose _

/-- Complement restricts to a bijection of two families when it exchanges membership. -/
def familyComplEquiv (A B : Finset (Finset (Fin e))) (h : ∀ I, I ∈ A ↔ Iᶜ ∈ B) : ↥A ≃ ↥B where
  toFun I := ⟨I.valᶜ, (h I.val).mp I.property⟩
  invFun J := ⟨J.valᶜ, (h J.valᶜ).mpr (by simpa only [compl_compl] using J.property)⟩
  left_inv I := Subtype.ext (compl_compl I.val)
  right_inv J := Subtype.ext (compl_compl J.val)

/-- Finset-family interface: supply the two face-complement membership criteria. -/
theorem rank_eq_of_compl_mem (src dst dualSrc dualDst : Finset (Finset (Fin e)))
    (hs : ∀ I, I ∈ src ↔ Iᶜ ∈ dualDst) (ht : ∀ J, J ∈ dst ↔ Jᶜ ∈ dualSrc) :
    (boundaryMatrix K (fun I : ↥src => I.val) (fun J : ↥dst => J.val)).rank =
      (boundaryMatrix K (fun J : ↥dualSrc => J.val) (fun I : ↥dualDst => I.val)).rank :=
  rank_eq_of_complement K (fun I : ↥src => I.val) (fun J : ↥dst => J.val)
    (fun J : ↥dualSrc => J.val) (fun I : ↥dualDst => I.val)
    (familyComplEquiv src dualDst hs) (familyComplEquiv dst dualSrc ht)
    (fun _ => rfl) (fun _ => rfl)

end Bresinsky.ComplementBoundaryRank
