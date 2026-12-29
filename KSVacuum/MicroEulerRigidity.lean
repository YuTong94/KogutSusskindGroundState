import KSVacuum.MicroEulerBoundary

/-!
# Scalar Dirichlet rigidity for a small radial defect
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {p w f : C(I,ℝ)}

theorem dirichlet_control (d : Rate p w) (e : Rate w f) (a : p 0 = 0) (b : p 1 = 0) :
    ‖p‖ ≤ 2*‖f‖ := by
  have y := d.boundary e a b
  have h : ‖w‖ ≤ 2*‖f‖ := by
    rw [y]
    simpa using velocity_norm (0:ℝ) 0 f
  have t := d.recover
  rw [a,position,map_zero,zero_add] at t
  exact (congrArg norm t).le.trans ((primitive_norm w).trans h)

theorem dirichlet_rigid (d : Rate p w) (e : Rate w f) (a : p 0 = 0) (b : p 1 = 0)
    (h : ∀ t, |f t| ≤ 1/4*|p t|) : p = 0 := by
  have c : ‖f‖ ≤ 1/4*‖p‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact (h t).trans (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) (by norm_num))
  exact norm_le_zero_iff.mp (by linarith [dirichlet_control d e a b])

end KSVacuum.Physical.MicroEuler
