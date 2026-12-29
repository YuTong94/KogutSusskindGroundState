import KSVacuum.CoverKernelCutoffPull
import KSVacuum.RootedJetSuccessor
import KSVacuum.VarianceSymmetryOrders

/-!
# The physical saddle and its homotopy integral ignore the input budget
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
open Perturbed.Variance Perturbed.Variance.Roots
open Filter Topology Metric
variable {k n m l N M T X Y d : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero T] [NeZero l]
  [NeZero X] [NeZero Y]
  {g f : Uneven.AxisMap d} {c B β γ J α A A' : ℝ}
  {D : Responses g f c} {G : Entries}
  (w : Window k) (s : P.StepData g f X Y c B β)
  (h : Series.Admissible G α A) (h' : Series.Admissible G α A')
  (p : 0 < α) (lγ : 0 < γ) (t : ClassicalSymmetry G)
  (cells : Assignment D γ J (8192*B))

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius

include s h h' p lγ t cells

variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (size' : FitsWindow n m l (depthAt w α A' γ J B))
include size size'

variable {V : Edge n m l → GroupQ} {δ : ℝ} (b : Curvature V δ)
  (small : δ ≤ curvatureLimit w α A γ J B)
  (small' : δ ≤ curvatureLimit w α A' γ J B)

include b small small'

theorem StepData.saddle_bound_eq (σ : ℝ) (hσ : |σ| ≤ 1) :
    P.saddle w α A γ J B D G σ V = P.saddle w α A' γ J B D G σ V :=
  same_point (P.classical_well V w h p lγ t hσ s.grids.child.east.toRepeats
      s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive b size small)
    (P.classical_well V w h' p lγ t hσ s.grids.child.east.toRepeats
      s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive b size' small')

/-- This equality uses the common parent field for the entire interpolation
from the quadratic action to the classical one. -/
theorem StepData.parentValue_bound_eq :
    P.parentValue w α A γ J B D G V = P.parentValue w α A' γ J B D G V := by
  have e := s.saddle_bound_eq P w h h' p lγ t cells size size' b small small'
  unfold parentValue
  apply congrArg P.gather
  funext x
  unfold childValue
  refine congrArg₂ (fun a b : ℝ => a+b) ?_ ?_
  · simp only [saddleField,e 0 (by simp)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro σ hσ
  rw [pathRoot,pathRoot,stationaryPath,stationaryPath,e σ ((abs_of_nonneg hσ.1).le.trans hσ.2)]

end KSVacuum.Haar.Forest.Rect.Mesh
