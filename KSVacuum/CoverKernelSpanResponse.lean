import KSVacuum.CoverKernelSpanCopies
import KSVacuum.CoverKernelSpanLifts
import KSVacuum.RootedJetResponse

/-!
# Actual response lifts as physical transitions on every replica
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized Linearized.Span
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y d : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β : ℝ}
open TreeChart TreeChart.Series
open scoped Quaternion
variable [NeZero T] [NeZero l] {r : ℕ} {u v : AxisMap r}
  {D : Responses g f c} {α A γ J : ℝ} (w : Window k)
  (s : P.StepData g f X Y c B β)
  (parent : PeriodicGrid.Family u v n m X Y c B β)
  (east : Cascade u g P.east.axis) (north : Cascade v f P.north.axis)
  (p : 0 < α) (lγ : 0 < γ) (cells : Assignment D γ J (8192*B))
  (size : FitsWindow n m l (depthAt w α A γ J B)) (pA : 0 ≤ A)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius

include s east north p lγ cells size pA

theorem StepData.response_transition :
    Linearized.Span.Transition parent P D (P.responseLift w α A γ J B D) :=
  ⟨s,east,north,P.response_least w p lγ s.grids.child.east.toRepeats
    s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive size pA⟩

theorem StepData.copied_transition (a b t : ℕ) [NeZero a] [NeZero b] [NeZero t] :
    Linearized.Span.Transition (copied_family parent a b) (P.copiesAlong a b t) D
      ((P.copiesAlong a b t).responseLift w α A γ J B D) :=
  (s.copiesAlong P a b t).response_transition (P.copiesAlong a b t) w
    (copied_family parent a b) east north p lγ cells
    ((P.copiesAlong_tiling a b t).parent.fits size) pA

theorem StepData.replica_transition (i : ℕ) :
    Linearized.Span.Transition (copied_family parent (replicaFactor i) (replicaFactor i))
      (P.replica i) D ((P.replica i).responseLift w α A γ J B D) :=
  s.copied_transition P w parent east north p lγ cells size pA
    (replicaFactor i) (replicaFactor i) (replicaFactor i)

end KSVacuum.Haar.Forest.Rect.Mesh
