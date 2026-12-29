import KSVacuum.RectStarRecenter
import KSVacuum.AtlasSmooth

/-!
# Analytic star log Jacobian in moving Haar frames near the flat coefficients
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

theorem contDiff_det {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : D → F →L[ℝ] F} {x : D} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => (A y).det) x := by
  let b := Module.finBasis ℝ F
  change ContDiffAt ℝ n (fun y => (A y).toLinearMap.det) x
  simp_rw [← LinearMap.det_toMatrix b]
  apply det_smooth
  intro i j
  simp only [LinearMap.toMatrix_apply]
  exact (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp x
    (h.clm_apply (contDiffAt_const (c := b j)))

theorem jac_smooth (hk : 0 < k) : ContDiffAt ℝ ω (jac (k := k)) 1 :=
  contDiff_det (derivative_smooth hk)

theorem log_jac_smooth (hk : 0 < k) :
    ContDiffAt ℝ ω (fun C : Coeff k => Real.log |jac C|) 1 := by
  simp only [Real.log_abs]
  exact (jac_smooth hk).log (by rw [jac_flat hk]; positivity)

theorem actual_log_jac (hk : 0 < k) :
    ContDiffAt ℝ ω (fun z : Coeff k × Angles => Real.log |jac (recenter z.1 z.2)|) (1,0) := by
  have h : ContDiffAt ℝ ω (fun C : Coeff k => Real.log |jac C|) (recenter 1 0) := by
    rw [recenter_zero]
    exact log_jac_smooth hk
  exact h.comp (f := Function.uncurry recenter) (1,0) recenter_smooth.contDiffAt

end KSVacuum.Haar.Forest.Rect.StarBlock
