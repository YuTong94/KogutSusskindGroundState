import KSVacuum.CoverKernelCutoffRoots
import KSVacuum.VarianceSymmetryJets
import KSVacuum.VarianceSymmetryParents

/-!
# Exact independence of the finite Taylor coefficients from the input bound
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

theorem StepData.orderChart_bound_germ (j : ℕ) (v : Energy.Lattice) :
    P.orderChart w α A γ J B D G j v =ᶠ[𝓝 0] P.orderChart w α A' γ J B D G j v := by
  have q := lt_min (curvatureLimit_pos s.rate.positive w α A γ J)
    (curvatureLimit_pos s.rate.positive w α A' γ J)
  filter_upwards [identity_curvature_germ (n := n) (m := m) (l := l) q] with X hx
  exact congrFun (s.parentOrder_bound_eq P w h h' p lγ t cells size size' hx
    (min_le_left _ _) (min_le_right _ _) j) (project n m l v)

/-- The two chart definitions give exactly the same finite Taylor tensors
of every degree and for every choice of slot window. -/
theorem StepData.rescaledJets_bound_eq (L : ℕ) :
    P.rescaledJets w α A γ J B D G L = P.rescaledJets w α A' γ J B D G L := by
  funext j d v q
  have e := s.orderChart_bound_germ P w h h' p lγ t cells size size' j v
  unfold rescaledJets parentJets jetTensor
  rw [(e.iteratedFDeriv ℝ d).eq_of_nhds]

end KSVacuum.Haar.Forest.Rect.Mesh
