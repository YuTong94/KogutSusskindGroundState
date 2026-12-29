import KSVacuum.ExponentialDensityTransition

/-!
# Exact determinant of the Hopf-to-log change at the midpoint
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)

theorem fromCube_matrix :
    fderiv ℝ fromCube center x = ![2*π*(x 1+x 2),-2*x 0,2*π*(x 2-x 1)] := by
  rw [fromCube_apply,ambient_rate,ambient_center]
  funext i
  rw [vector_coord]
  fin_cases i <;> simp [tangentCoord,axisQ,Quaternion.inner_def]
  · linear_combination 4*π*(x 1+x 2)*r_square
  · linear_combination -4*x 0*r_square
  linear_combination 4*π*(x 2-x 1)*r_square

theorem fromCube_det : (fderiv ℝ fromCube center).det = 16 * π^2 := by
  let f := fderiv ℝ fromCube center
  change f.toLinearMap.det = _
  have e (i j : Fin 3) : LinearMap.toMatrix' f.toLinearMap i j =
      ![2*π*(unit j 1+unit j 2),-2*unit j 0,2*π*(unit j 2-unit j 1)] i := by
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (fromCube_matrix (unit j)) i
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_three]
  simp [e,unit]
  ring

end KSVacuum.Atlas.ExponentialDensity
