import KSVacuum.MicroHeatCharacter
import KSVacuum.LemmaTwo
import KSVacuum.RectFillMetric
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Radius-two distance in quaternion and intrinsic coordinates
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf Forest.Rect InnerProductGeometry

theorem geodesic_round (p q : GroupQ) :
    geodesic p q = roundDistance (reprQ (p*q⁻¹)) := rfl

theorem geodesic_angle (p q : GroupQ) :
    geodesic p q = 2 * angle (reprQ p) (reprQ q) := by
  rw [geodesic,classAngle,a,map_mul,inv_repr,angle,repr_unit,repr_unit,one_mul,
    div_one,Quaternion.inner_def]

theorem geodesic_bounds (p q : GroupQ) : 0 ≤ geodesic p q ∧ geodesic p q ≤ 2*π := by
  have h := classAngle_range (p*q⁻¹)
  unfold geodesic
  exact ⟨mul_nonneg zero_le_two h.1,mul_le_mul_of_nonneg_left h.2 zero_le_two⟩

theorem geodesic_chord (p q : GroupQ) :
    2 * dist p q ≤ geodesic p q ∧ geodesic p q ≤ π * dist p q := by
  rw [geodesic_round,← end_dist p q,dist_repr,map_one]
  exact chord_round (repr_unit _)

theorem geodesic_triangle (p q z : GroupQ) :
    geodesic p z ≤ geodesic p q + geodesic q z := by
  rw [geodesic_angle,geodesic_angle,geodesic_angle,← mul_add]
  exact mul_le_mul_of_nonneg_left (angle_le_angle_add_angle _ _ _) zero_le_two

theorem geodesic_comm (p q : GroupQ) : geodesic p q = geodesic q p := by
  rw [geodesic_angle,geodesic_angle,angle_comm]

@[simp] theorem geodesic_self (p : GroupQ) : geodesic p p = 0 :=
  le_antisymm ((geodesic_chord p p).2.trans_eq (by simp)) (geodesic_bounds p p).1

@[simp] theorem geodesic_right (p q u : GroupQ) : geodesic (p*u) (q*u) = geodesic p q := by
  rw [geodesic,geodesic,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

@[simp] theorem geodesic_left (p q u : GroupQ) : geodesic (u*p) (u*q) = geodesic p q := by
  rw [geodesic,geodesic,mul_inv_rev,← mul_assoc,mul_assoc u p,classAngle_comm,
    inv_mul_cancel_left]

theorem geodesic_continuous : Continuous (Function.uncurry geodesic) :=
  continuous_const.mul (classAngle_continuous.comp
    (show Continuous (fun q : GroupQ × GroupQ => q.1*q.2⁻¹) by fun_prop))

end KSVacuum.Physical.PW.Micro
