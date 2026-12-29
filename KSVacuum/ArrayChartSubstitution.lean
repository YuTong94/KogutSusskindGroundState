import KSVacuum.ArrayChartPieces
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Local Haar change of variables with the pointwise moving-frame determinant
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))
variable {S : Set (I → SU2)} (p : S ⊆ region d g) (q : MapsTo f S (region d (f g)))

include h p q

theorem substitute (hs : MeasurableSet S) (ht : MeasurableSet (f '' S))
    (a : ∀ u ∈ S, Regular f u) (e : InjOn f S) (F : (I → SU2) → ℝ≥0∞) :
    (∫⁻ v in f '' S, F v ∂Haar.product linkHaar I) =
      ∫⁻ u in S, ENNReal.ofReal (jacobian f u) * F (f u) ∂Haar.product linkHaar I := by
  have t : f '' S ⊆ region d (f g) := image_subset_iff.mpr q
  have v (x) (hx : x ∈ pull d g S) : HasFDerivWithinAt (relative g f)
      (fderiv ℝ (relative g f) x) (pull d g S) x :=
    (relative_deriv h g x f (a _ hx.1)).hasFDerivAt.hasFDerivWithinAt
  rw [chart_integral h (f g) ht t,chart_integral h g hs p,pull_image h g f p q,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (pull_meas g hs) v
      (pull_inj h g f q e)]
  apply setLIntegral_congr_fun (pull_meas _ hs)
  intro x hx
  have b : put (f g) (relative g f x) = f (put g x) := put_read _ _ (q hx.1)
  dsimp only
  rw [b,← mul_assoc,density_id h g x f (a _ hx.1) hx.2 (q hx.1),mul_assoc]

end KSVacuum.Atlas.ArrayChart
