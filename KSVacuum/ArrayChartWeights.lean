import KSVacuum.ArrayChartIdentity

/-!
# Cancellation of the two coordinate densities in the moving Jacobian
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))

include h

theorem jac_pos (hx : x ∈ coords d I) : 0 < jac d x :=
  Finset.prod_pos fun i _ => h.jac_pos ((mem_coords _).mp hx i)

theorem jac_id (a : Regular f (put g x)) (p : x ∈ coords d I)
    (q : f (put g x) ∈ region d (f g)) :
    |(fderiv ℝ (relative g f) x).det| * jac d (relative g f x) =
      jac d x * jacobian f (put g x) := by
  have r := congrArg abs (det_id h g x f a q)
  rw [abs_mul,abs_mul,abs_of_pos (change_pos h (relative g f x) (read_mem _ _ q)),
    abs_of_pos (change_pos h _ p)] at r
  rw [jac_diagonal,jac_diagonal,jacobian]
  linear_combination (linkScale d)^Fintype.card I * r

theorem density_id (a : Regular f (put g x)) (p : x ∈ coords d I)
    (q : f (put g x) ∈ region d (f g)) :
    ENNReal.ofReal |(fderiv ℝ (relative g f) x).det| * weight d (relative g f x) =
      weight d x * ENNReal.ofReal (jacobian f (put g x)) := by
  rw [weight_eq h x p,weight_eq h (relative g f x) (read_mem _ _ q),← ENNReal.ofReal_mul (abs_nonneg _),
    jac_id h g x f a p q,ENNReal.ofReal_mul (jac_pos h x p).le]

end KSVacuum.Atlas.ArrayChart
