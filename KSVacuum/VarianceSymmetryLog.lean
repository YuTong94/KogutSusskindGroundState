import KSVacuum.VarianceSymmetryCFC
import KSVacuum.VarianceSymmetryTrace
import KSVacuum.VarianceSymmetryTransport
import KSVacuum.VarianceRootLogJacobi

/-!
# Gauge invariance of each rooted three-colour diagonal trace of the forward log Jacobian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Roots Radial
open Matrix Hessian
open scoped MatrixOrder
namespace Orthogonal
variable {I : Type} [Fintype I] [DecidableEq I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
  (h : Orthogonal T)

include h

theorem rotateMatrix_curve (P D : Mat I) (t : ℝ) :
    h.rotateMatrix (traceCurve P D t) =
      traceCurve (h.rotateMatrix P) (h.rotateMatrix D) t := by
  simp only [traceCurve,blend,map_mul,h.rotateMatrix_inv,map_add,map_smul,map_sub]

theorem rotateMatrix_logCorrection {P D : Mat I}
    (d : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend P D t).det ≠ 0) :
    logCorrection (h.rotateMatrix P) (h.rotateMatrix D) =
      h.rotateMatrix (logCorrection P D) := by
  rw [h.rotateMatrix_apply (logCorrection P D)]
  exact frame_integral (frameMatrix T) (curve_regular d)
    (fun t _ => (h.rotateMatrix_curve P D t).symm)

end Orthogonal

variable {I : Type} [Fintype I] [DecidableEq I] (A : I → Triple →L[ℝ] Triple)
  (a : ∀ j, Orthogonal (A j)) {P D : Mat (I × Fin 3)}
include a

theorem blocks_diagonalLog (p : P.PosDef)
    (d : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend (CFC.sqrt P) D t).det ≠ 0) (i : I) :
    ∑ c, diagonalLog ((frameMatrix (blocks A))ᴴ * P * frameMatrix (blocks A))
      ((frameMatrix (blocks A))ᴴ * D * frameMatrix (blocks A)) (i,c) =
      ∑ c, diagonalLog P D (i,c) := by
  have h := blocks_orthogonal A a
  have e : cfc log ((frameMatrix (blocks A))ᴴ * P * frameMatrix (blocks A)) =
      (frameMatrix (blocks A))ᴴ * (cfc log P) * frameMatrix (blocks A) :=
    (h.rotateMatrix_cfc p.isHermitian log).symm
  have l : logCorrection ((frameMatrix (blocks A))ᴴ * CFC.sqrt P * frameMatrix (blocks A))
      ((frameMatrix (blocks A))ᴴ * D * frameMatrix (blocks A)) =
      (frameMatrix (blocks A))ᴴ * logCorrection (CFC.sqrt P) D * frameMatrix (blocks A) :=
    h.rotateMatrix_logCorrection d
  simp only [diagonalLog,h.square_root p,e,l,sum_add_distrib,← mul_sum,
    block_diagonal A i a]

end KSVacuum.Perturbed.Variance
