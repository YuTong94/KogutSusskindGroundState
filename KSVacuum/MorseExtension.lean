import KSVacuum.MorseVariation

/-!
# The canonical extended potential at the stationary point and its variation bounds
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed Perturbed.Radial
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid (I × Fin 3)} {Q : Space I → Mat (I × Fin 3)}
  {f E A W : Space I → ℝ} {r : WithTop ℕ∞}

namespace Coordinates

def localPotential (R : ℝ) (f A : Space I → ℝ) :=
  transformed (shifted R f A) (chart (averaged R f)) (R/2)

def extended (V α c M R : ℝ) (k : ℕ) (f A : Space I → ℝ) :=
  smoothRepresentative (averaged R f) V α c (2*M) (R/2) k (shifted R f A)

def sampleRadius (V α c M R L : ℝ) (k : ℕ) :=
  integrationScale V α c (2*M) (R/2) (2*L) k

def clipRadius (V α c M R : ℝ) (k : ℕ) := cutScale V α c (2*M) (R/2) k

namespace Well
variable (t : Well G α c M V R L k f)
  (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
  (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)
include t hr

omit [DecidableEq I] in
theorem sample_pos : 0 < sampleRadius V α c M R L k :=
  t.averaged_family.integration_pos (half_pos hr)

omit [DecidableEq I] in
theorem clip_pos : 0 < clipRadius V α c M R k :=
  t.averaged_family.cutScale_pos (half_pos hr)

theorem unchanged (A : Space I → ℝ) (p : ℕ) :
    iteratedFDeriv ℝ p (extended V α c M R k f A) 0 =
      iteratedFDeriv ℝ p (localPotential R f A) 0 :=
  t.averaged_family.representative_derivatives (half_pos hr) _ p

include hc hf ha

theorem local_smooth :
    ∀ x ∈ closedBall 0 (2*clipRadius V α c M R k),
      ContDiffAt ℝ ∞ (localPotential R f A) x :=
  t.averaged_family.inner_smooth (contractions hr.le hc).2 (half_pos hr)
    (by simpa using t.forward_smooth hf) (t.shifted_smooth ha)

theorem all_smooth : ContDiff ℝ ∞ (extended V α c M R k f A) :=
  extension_smooth (t.clip_pos hr) le_rfl (t.local_smooth hr hc hf ha)

theorem some_variation :
    ∃ D, Perturbed.Variation (closedBall 0 (2*clipRadius V α c M R k)) D (localPotential R f A) :=
  variation_compact (t.local_smooth hr hc hf ha)

end Well
end Coordinates

end KSVacuum.Hessian
