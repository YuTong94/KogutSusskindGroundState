import KSVacuum.CoverKernelCutoffJets
import KSVacuum.CoverKernelSpanCopies
import KSVacuum.VarianceSymmetryOutputs

/-!
# Independence of the extracted cover arrays from the input bound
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

omit s h h' p lγ t cells in
private theorem shrink_window {n m l i j : ℕ} (b : FitsWindow n m l i) (q : j ≤ i) :
    FitsWindow n m l j := by
  unfold FitsWindow at *
  omega

/-- The replicas eventually accommodate both depth requirements, even if
the original mesh does not accommodate either of them. -/
theorem StepData.replicatedJets_bound_eq :
    P.replicatedJets w α A γ J B D G =ᶠ[atTop] P.replicatedJets w α A' γ J B D G := by
  filter_upwards [eventually_ge_atTop (depthAt w α A γ J B),
    eventually_ge_atTop (depthAt w α A' γ J B)] with i z z'
  have room := replica_fits (n := n) (m := m) (l := l) i
  exact (s.replica P i).rescaledJets_bound_eq (P.replica i) w h h' p lγ t cells
    (shrink_window room z) (shrink_window room z') i

theorem StepData.coverEntries_bound_eq :
    P.coverEntries w α A γ J B D G = P.coverEntries w α A' γ J B D G := by
  funext j d v q
  unfold coverEntries limitEntries
  split
  · apply congrArg Filter.lim
    apply Filter.map_congr
    filter_upwards [s.replicatedJets_bound_eq P w h h' p lγ t cells] with i hi
    exact congrArg (fun U : Entries => U j d v q) hi
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh
