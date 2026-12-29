import KSVacuum.MicroLocalPropagation
import KSVacuum.MicroLocalAxis
import KSVacuum.MicroLocalTame

/-!
# Uniform locality of the complex angular momentum density
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}

def chargeMomentum (r : ℝ) := 4*(‖realQ‖*(2*r*(‖flipQ‖*axisPrice)))

theorem bilinear_bound {w z : Biquat} (b : ‖w‖ ≤ 2*r) (c : ‖z‖ ≤ axisPrice) :
    ‖4*bilinear w z‖ ≤ chargeMomentum r := by
  rw [norm_mul,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  exact (realQ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le ..).trans (mul_le_mul b ((flipQ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left c (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans b))) (norm_nonneg _))

theorem bilinear_change {w v z : Biquat} (b : ‖w-v‖ ≤ 2*r*C)
    (c : ‖z‖ ≤ axisPrice) :
    ‖4*bilinear w z - 4*bilinear v z‖ ≤ chargeMomentum r * C := by
  have u : ‖flipQ z‖ ≤ ‖flipQ‖*axisPrice :=
    (flipQ.le_opNorm _).trans (mul_le_mul_of_nonneg_left c (norm_nonneg _))
  rw [← mul_sub,bilinear,bilinear,← map_sub,← sub_mul,norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((realQ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le ..).trans (mul_le_mul b u (norm_nonneg _)
      ((norm_nonneg _).trans b))) (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold chargeMomentum
  ring

end KSVacuum.Physical.MicroEuler.Locality
