import KSVacuum.ArrayChartGeometry

/-!
# Determinant of a change between right-translated product charts
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)

def change (x y : I → Color) (i : I) := move (rotate (x i))⁻¹ (y i)

omit [Fintype I] in
theorem change_eq : read (put g x) (put g y) = change x y := by
  funext i
  simp [read,put,change,move,mul_assoc]

omit [Fintype I] in
@[simp] theorem change_center : change x x = 0 := by
  funext i
  simp [change,move]

def factor (i : I) := fderiv ℝ (move (rotate (x i))⁻¹) (x i)

def diagonal (x : I → Color) : (I → Color) →L[ℝ] (I → Color) :=
  ContinuousLinearMap.pi fun i => (factor x i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Color) i)

theorem change_deriv : HasFDerivAt (change x) (diagonal x) x :=
  hasFDerivAt_pi.mpr fun i => (move_deriv (rotate (x i))⁻¹ (x i)).hasFDerivAt.comp
    (f := fun y : I → Color => y i) x (hasFDerivAt_apply i x)

theorem change_det : (diagonal x).det = ∏ i, linkJac (x i) :=
  LinearMap.det_pi fun i => (factor x i).toLinearMap

theorem jac_diagonal (d : ℝ) : jac d x = (linkScale d)^Fintype.card I * (diagonal x).det := by
  simp [jac,haarJac,Finset.prod_mul_distrib,change_det]

include h

theorem change_pos (hx : x ∈ coords d I) : 0 < (diagonal x).det := by
  rw [change_det]
  exact Finset.prod_pos fun i _ => h.positive ((mem_coords _).mp hx i)

theorem weight_eq (hx : x ∈ coords d I) : weight d x = ENNReal.ofReal (jac d x) := by
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => (h.jac_pos ((mem_coords x).mp hx i)).le)).symm

end KSVacuum.Atlas.ArrayChart
