import KSVacuum.MorseDensity

/-!
# Agreement, smoothness and derivatives without any boundary regularity of the image
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed Perturbed.Radial
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid (I × Fin 3)} {Q : Space I → Mat (I × Fin 3)}
  {E A W : Space I → ℝ} {r : WithTop ℕ∞}

namespace Family
variable (h : Family G α c M V k R L Q) (hR : 0 < R)
include h hR

theorem representative_eq (A : Space I → ℝ) :
    Set.EqOn (smoothRepresentative Q V α c M R k A) (transformed A (chart Q) R)
      (chart Q '' closedBall 0 (integrationScale V α c M R L k)) :=
  (Radial.agrees (h.cutScale_pos hR) _).mono h.small_image

theorem representative_ae (A : Space I → ℝ) {S : Set (Space I)}
    (t : S ⊆ closedBall 0 (integrationScale V α c M R L k)) :
    ∀ᵐ w ∂MeasureTheory.volume.restrict (chart Q '' S),
      smoothRepresentative Q V α c M R k A w = transformed A (chart Q) R w := by
  apply Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono
    (Set.image_mono (f := chart Q) t) le_rfl))
  apply ae_restrict_of_forall_mem _ (fun _ hw => h.representative_eq hR A hw)
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    (h.chart_lipschitz.continuousOn.mono (closedBall_subset_closedBall integration_le))).measurableSet

theorem representative_derivatives (A : Space I → ℝ) (p : ℕ) :
    iteratedFDeriv ℝ p (smoothRepresentative Q V α c M R k A) 0 =
      iteratedFDeriv ℝ p (transformed A (chart Q) R) 0 :=
  derivatives_agree (h.cutScale_pos hR) _ p

theorem representative_smooth (hs : Small V α c M k L R)
    (hr : r ≤ ∞)
    (hf : ∀ x ∈ ball 0 R, ContDiffAt ℝ (r+1) (chart Q) x)
    (ha : ∀ x ∈ ball 0 R, ContDiffAt ℝ r A x) :
    ContDiff ℝ r (smoothRepresentative Q V α c M R k A) :=
  extension_smooth (h.cutScale_pos hR) hr (h.inner_smooth hs hR hf ha)

end Family

end KSVacuum.Hessian
