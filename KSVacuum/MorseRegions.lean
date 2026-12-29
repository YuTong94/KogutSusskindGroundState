import KSVacuum.MorseRepresentative
import KSVacuum.RegularEstimate

/-!
# A Gaussian interpolation for every measurable restriction in the nested integration cube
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

theorem Family.smooth_regions (h : Family G α c M V k R L Q)
    (hs : Small V α c M k L R) (hR : 0 < R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (l : Perturbed.Variation (closedBall 0 (2*cutScale V α c M R k)) B
      (transformed A (chart Q) R))
    (ha : 0 < a) (v : 2*rootCost V α c M k*a ≤ b) :
    let Y := smoothRepresentative Q V α c M R k A
    let D := B*(3*Radial.slope (cutScale V α c M R k))
    Potential D Y ∧ (∃ d, ∀ x, |Y x| ≤ d) ∧
      ExpansionOn E A Y (integrationScale V α c M R L k) D a b := by
  have y := extension_potential (h.cutScale_pos hR) l
  have d := Radial.bounded (h.cutScale_pos hR) l.lipschitz.continuousOn
  refine ⟨y,d,?_⟩
  intro z hz j q S m t u
  have t' := t.trans (closedBall_subset_closedBall integration_le)
  exact (h.local_mass hs e m t' (h.representative_ae hR A t) y hz ha u v j q).expand hz y.cont d

end KSVacuum.Hessian
