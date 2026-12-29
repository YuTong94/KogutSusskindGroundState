import KSVacuum.RectStarDifferential

/-!
# Flat derivative and exact eighteen-dimensional determinant of the logarithmic star map
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

open LinearMap

def linear (k : ℕ) : Angles →ₗ[ℝ] Angles :=
  LinearMap.pi fun i => (response (k:ℝ)⁻¹).comp (LinearMap.proj i)

theorem linear_det (k : ℕ) : (linear k).det = ((k:ℝ)⁻¹)^24 := by
  rw [show (linear k).det = ∏ _ : Fin 3, (response (k:ℝ)⁻¹).det from
        det_pi (fun _ : Fin 3 => response (k:ℝ)⁻¹),determinant,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin,← pow_mul]

def row (k : ℕ) (i : Fin 3) (j : Fin 6) : Angles →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (unpack.comp (tangentMean k j))

theorem row_deriv (hk : 0 < k) (i : Fin 3) :
    HasFDerivAt (fun y => equation (1 : Coeff k) y i j) (row k i j) 0 :=
  (hasFDerivAt_apply (𝕜 := ℝ) i (localLog (mean (1 : Coeff k) 0 j))).comp
    (f := fun y => localLog (mean (1 : Coeff k) y j)) 0 (log_column_deriv j hk)

theorem equation_deriv (hk : 0 < k) :
    HasFDerivAt (equation (1 : Coeff k)) (linear k).toContinuousLinearMap 0 := by
  have e : (linear k).toContinuousLinearMap =
      ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (row k i)) := by
    apply ContinuousLinearMap.ext
    intro Y
    funext i j
    exact (column_action Y j hk i).symm
  rw [e]
  exact hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => row_deriv j hk i

theorem flat_determinant (hk : 0 < k) :
    |(fderiv ℝ (equation (1 : Coeff k)) 0).toLinearMap.det| = ((k:ℝ)⁻¹)^24 := by
  rw [(equation_deriv hk).fderiv]
  change |(linear k).det| = _
  rw [linear_det,abs_of_nonneg (by positivity)]

end KSVacuum.Haar.Forest.Rect.StarBlock
