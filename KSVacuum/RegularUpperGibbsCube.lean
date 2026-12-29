import KSVacuum.VarianceSymmetryHistoryKernel
import KSVacuum.NeumannLaw

/-!
# The full scalar integration cube and regular tube lie inside the chart core
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z S W : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove

variable {h : GridMove U V} (r : h.HistoryStep α A ρ z G F S W)
  {y : V.Links} {D : Neumann.Box h.P.Scalar} {Q : Neumann.Potential h.P.Scalar}

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth gridJetRate rootJetBudget

theorem cube_core {x : h.P.Scalar → ℝ} (p : x ∈ h.fullCube α A) :
    ‖x‖ ≤ h.w.core := by
  have d := below_core h.w α A (rateOf β) (matrixPrice B β) B
  apply (mem_closedBall_zero_iff.mp p).trans
  rw [cubeRadius,Hessian.Coordinates.sampleRadius]
  refine le_trans (div_le_div_of_nonneg_right Hessian.integration_le (by norm_num)) ?_
  linarith only [d,h.w.core_pos]

include r

theorem HistoryStep.tube_box (a : y ∈ V.good ρ (h.k*z)) :
    h.P.tube h.w y (threshold ρ z) ⊆ h.fullCube α A := by
  exact (h.P.tube_outer y h.w (r.domain a) r.childAngle.1 r.childAngle.2).trans
    (closedBall_subset_closedBall r.captured)

theorem HistoryStep.tube_core (a : y ∈ V.good ρ (h.k*z)) :
    ∀ x ∈ h.P.tube h.w y (threshold ρ z), ‖x‖ ≤ h.w.core :=
  fun _ hx => cube_core (h := h) (r.tube_box a hx)

theorem HistoryStep.law_core (a : y ∈ V.good ρ (h.k*z)) :
    ∀ᵐ x ∂(D.law (z⁻¹ • Q.U)).restrict (h.P.tube h.w y (threshold ρ z)),
      ‖x‖ ≤ h.w.core := by
  filter_upwards [ae_restrict_mem (h.P.tube_measurable y h.w (r.domain a) (threshold ρ z))]
    with x hx
  exact r.tube_core a x hx

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
