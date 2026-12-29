import KSVacuum.RootedJetPhysicalSpan
import KSVacuum.RootedJetResponseFrame

/-!
# A physical one-step transfer gives the initial tower witness
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized Linearized.Span TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y d : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β μ C : ℝ} {r : ℕ} {u v : AxisMap r}
  {s₀ : PeriodicGrid.Family u v n m X Y c B β}
  {τ : LiftTower N M T n m l} {R : CoverTransfer}
variable {D : Responses g f c} {α A γ J : ℝ}
  (w : Window k) (s : P.GridStep g f u v X Y c B β)
  (p : 0 < α) (lγ : 0 < γ) (cells : Assignment D γ J (8192*B))
  (size : FitsWindow n m l (depthAt w α A γ J B)) (pA : 0 ≤ A)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius

theorem GridStep.tower_directions :
    (s.tower P w p lγ cells size pA).Directions |stationaryRate w α A γ J B 1| :=
  P.responseTower_directions w p lγ s.input.grids.child.east.toRepeats s.input.grids.child.north.toRepeats
      s.input.cover s.input.aspect cells s.input.rate.positive size pA

theorem GridStep.physicalSpan :
    (s.tower P w p lγ cells size pA).PhysicalSpan s.quotient (P.coverStep w α A γ J B D) := by
  have a := s.physical P w p lγ cells size pA
  refine ⟨a.tracks,fun j => by rw [a.pitch]; exact (a.lifts j).realized,?_,?_⟩
  · exact P.responseTower_gauge w p lγ s.input.grids.child.east.toRepeats s.input.grids.child.north.toRepeats
      s.input.cover s.input.aspect cells s.input.rate.positive size pA
  refine ⟨rfl,rfl,?_⟩
  funext x
  exact (P.replica_row_eq w p lγ s.input.grids.child.east.toRepeats s.input.grids.child.north.toRepeats
      s.input.cover s.input.aspect cells s.input.rate.positive size pA x).symm

end KSVacuum.Haar.Forest.Rect.Mesh
