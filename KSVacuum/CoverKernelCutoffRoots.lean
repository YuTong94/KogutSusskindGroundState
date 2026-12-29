import KSVacuum.CoverKernelCutoffStationary
import KSVacuum.VarianceRootChart

/-!
# Budget independence of every rooted coefficient at the stationary chart origin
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

/-- The two pulled inputs need only agree locally. They can differ after
the smooth truncations have left the identity region. -/
theorem StepData.bulkRootInputs_germ (i : P.BulkRoot) (j : ℕ) :
    P.bulkRootInputs w α A γ J B D G V i j =ᶠ[𝓝 0] P.bulkRootInputs w α A' γ J B D G V i j := by
  have hσ : |(1:ℝ)| ≤ 1 := by simp
  exact same_pull
    (P.classical_well V w h p lγ t (σ := 1) hσ s.grids.child.east.toRepeats
      s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive b size small)
    (P.classical_well V w h' p lγ t (σ := 1) hσ s.grids.child.east.toRepeats
      s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive b size' small')
    (free_pos s.rate.positive w α A γ J) (cube_limit w α A γ J B)
    (free_pos s.rate.positive w α A' γ J) (cube_limit w α A' γ J B)
    (P.rawTerm w G V) i j

theorem StepData.bulkInputs_germ (j : ℕ) :
    P.bulkInputs w α A γ J B D G V j =ᶠ[𝓝 0] P.bulkInputs w α A' γ J B D G V j := by
  have a := (P.physical_split V w h p lγ t s.grids.child.east.toRepeats
    s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive b size small).split
  have a' := (P.physical_split V w h' p lγ t s.grids.child.east.toRepeats
    s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive b size' small').split
  rw [Split.together a j,Split.together a' j]
  apply germ_total
  intro i _
  exact s.bulkRootInputs_germ P w h h' p lγ t cells size size' b small small' i j

theorem StepData.parentCoefficient_bound_eq (j : ℕ) :
    P.parentCoefficient w α A γ J B D G V j = P.parentCoefficient w α A' γ J B D G V j := by
  funext v
  unfold parentCoefficient cellField
  apply sum_congr rfl
  intro i _
  exact (part_local (s.bulkInputs_germ P w h h' p lγ t cells size size' b small small')
    (s.bulkRootInputs_germ P w h h' p lγ t cells size size' b small small' i) j).eq_of_nhds

theorem StepData.parentOrder_bound_eq (j : ℕ) :
    P.parentOrder w α A γ J B D G V j = P.parentOrder w α A' γ J B D G V j := by
  cases j with
  | zero => exact s.parentValue_bound_eq P w h h' p lγ t cells size size' b small small'
  | succ j => exact s.parentCoefficient_bound_eq P w h h' p lγ t cells size size' b small small' j

end KSVacuum.Haar.Forest.Rect.Mesh
