import KSVacuum.MorseExtension
import KSVacuum.SmoothExtensionCompact

/-!
# The same smooth extension for all admissible restrictions at the selected stationary point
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

def extendedCost (V α c M R B : ℝ) (k : ℕ) :=
  B*(3*Radial.slope (clipRadius V α c M R k))

def innerWidth (V α c M b : ℝ) (k : ℕ) :=
  b/(1+2*rootCost V α c (2*M) k)

namespace Well
variable (t : Well G α c M V R L k f)
  (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
  (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)
include t

omit [DecidableEq I] in
theorem widths (hb : 0 < b) :
    0 < innerWidth V α c M b k ∧ 2*rootCost V α c (2*M) k * innerWidth V α c M b k ≤ b := by
  have p := t.averaged_family.center.rootCost_nonneg t.family.volume k
  unfold innerWidth
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

include hr

theorem derivatives_bounded (hc : R ≤ cubeSize V α c M L k)
    (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
    (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z) (p : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ p (extended V α c M R k f A) x‖ ≤ C :=
  bounded_all (t.clip_pos hr) (localPotential R f A) (t.all_smooth hr hc hf ha) p

include hc

theorem sampling (hb : 0 < b)
    (d : Perturbed.Variation (closedBall 0 (2*clipRadius V α c M R k)) B (localPotential R f A)) :
    let Y := extended V α c M R k f A
    let D := extendedCost V α c M R B k
    Potential D Y ∧ (∃ u, ∀ x, |Y x| ≤ u) ∧
      ExpansionOn (shifted R f f) (shifted R f A) Y (sampleRadius V α c M R L k) D
        (innerWidth V α c M b k) b :=
  t.averaged_family.smooth_regions (contractions hr.le hc).2 (half_pos hr)
    t.morse_identity d (t.widths hb).1 (t.widths hb).2

include hf ha

theorem sampling_exists (hb : 0 < b) :
    let Y := extended V α c M R k f A
    ContDiff ℝ ∞ Y ∧ ∃ D, Potential D Y ∧ (∃ u, ∀ x, |Y x| ≤ u) ∧
      ExpansionOn (shifted R f f) (shifted R f A) Y (sampleRadius V α c M R L k) D
        (innerWidth V α c M b k) b := by
  obtain ⟨B,w⟩ := t.some_variation hr hc hf ha
  exact ⟨t.all_smooth hr hc hf ha,_,t.sampling hr hc hb w⟩

end Well
end Coordinates

end KSVacuum.Hessian
