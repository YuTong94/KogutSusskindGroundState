import KSVacuum.NeumannChart
import KSVacuum.HessianChartFrame

/-!
# Centered Neumann boxes and the two derivatives of a smooth scalar function
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal
namespace KSVacuum.Neumann

open Hessian Hessian.Coordinates
variable {I : Type} [Fintype I] [DecidableEq I] {R : ℝ} {f : (I → ℝ) → ℝ}

def centeredBox (I : Type) {R : ℝ} (h : 0 < R) : Box I :=
  ⟨fun _ => -R,fun _ => R,fun _ => neg_lt_self h⟩

omit [DecidableEq I] in
theorem centered_carrier (h : 0 < R) :
    (centeredBox I h).carrier = closedBall 0 R := by
  ext x
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg h.le]
  change ((∀ i, -R ≤ x i) ∧ (∀ i, x i ≤ R)) ↔ _
  simp only [Real.norm_eq_abs,abs_le,forall_and]

omit [Fintype I] in
theorem update_tangent (x : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (fun s => Function.update x i s) (axis i) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases e : j = i
  · subst j
    simpa [axis_at] using hasDerivAt_id' t
  simp only [Function.update_of_ne e,axis_at,ite_eq_right e]
  exact hasDerivAt_const t _

def ofSmooth (d : ContDiff ℝ 2 f) : Potential I where
  U := ⟨f,d.continuous⟩
  A i := ⟨fun x => Coordinates.force f x i,
    (d.continuous_fderiv (by norm_num)).clm_apply continuous_const⟩
  H i j := ⟨fun x => matrix f x j i,by
    have t : ContDiff ℝ 1 (fderiv ℝ f) := d.fderiv_right (by norm_num)
    exact ((t.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := axis i))).clm_apply (continuous_const (y := axis j))⟩
  dU i x t := (d.differentiable (by norm_num) (Function.update x i t)).hasFDerivAt.comp_hasDerivAt
    t (update_tangent x i t)
  dA i j x t := by
    have u : ContDiff ℝ 1 (fderiv ℝ f) := d.fderiv_right (by norm_num)
    have v := (u.differentiable (by norm_num) (Function.update x i t)).hasFDerivAt.comp_hasDerivAt
      t (update_tangent x i t)
    exact (ContinuousLinearMap.apply ℝ ℝ (axis j)).hasFDerivAt.comp_hasDerivAt t v

end KSVacuum.Neumann
