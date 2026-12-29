import KSVacuum.RootedJetSpanFirst

/-!
# Extending a physical full-span witness by a compatible grid step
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
variable {N₀ M₀ T₀ : ℕ} [NeZero N₀] [NeZero M₀] [NeZero T₀]
  {Z : LiftTower N₀ M₀ T₀ N M T}

theorem GridStep.extendSpan (a : Z.PhysicalSpan s.input.grids.child R) :
    (Z.thenLift (s.tower P w p lγ cells size pA)).PhysicalSpan s.quotient
      (R.combine (P.coverStep w α A γ J B D)) := by
  have b := s.physicalSpan P w p lγ cells size pA
  refine ⟨a.tracks.snoc P s.east s.north s.input.grids.time,?_,?_,?_⟩
  · intro j
    exact (s.input.replica_transition P w s.quotient s.east s.north p lγ cells size pA j).snoc
      (a.lifts j)
  · exact LiftTower.Gauge.thenLift _ _ a.gauge b.gauge
  · have z : 0 < β/2/2/2 := by have := s.input.rate.pos; positivity
    exact a.realizes.combine b.realizes a.bounds b.bounds z le_rfl
      (s.tower_directions P w p lγ cells size pA) a.gauge

end KSVacuum.Haar.Forest.Rect.Mesh
