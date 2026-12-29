import KSVacuum.CoverKernelSpanTower

/-!
# The actual first and subsequent grid steps in physical response towers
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
variable {r : ℕ} {u v : AxisMap r}

/-- Independent copies preserve both response families and the coupling
chosen by the rectangular transition. -/
theorem GridStep.copiesAlong (s : P.GridStep g f u v X Y c B β)
    (a b t : ℕ) [NeZero a] [NeZero b] :
    (P.copiesAlong a b t).GridStep g f u v (X*a) (Y*b) c B β :=
  ⟨s.input.copiesAlong P a b t,copied_family s.quotient a b,s.cover,s.test,s.east,s.north⟩

theorem GridStep.replica (s : P.GridStep g f u v X Y c B β) (i : ℕ) :
    (P.replica i).GridStep g f u v (X*replicaFactor i) (Y*replicaFactor i) c B β :=
  s.copiesAlong P (replicaFactor i) (replicaFactor i) (replicaFactor i)

variable [NeZero T] [NeZero l] {D : Responses g f c} {α A γ J : ℝ}
  (w : Window k) (s : P.GridStep g f u v X Y c B β)
  (p : 0 < α) (lγ : 0 < γ) (cells : Assignment D γ J (8192*B))
  (size : FitsWindow n m l (depthAt w α A γ J B)) (pA : 0 ≤ A)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius

/-- Use either `first_grid` or `next_grid` with the same physical tower. -/
def GridStep.tower : LiftTower N M T n m l :=
  P.responseTower w p lγ s.input.grids.child.east.toRepeats s.input.grids.child.north.toRepeats
    s.input.cover s.input.aspect cells s.input.rate.positive size pA

theorem GridStep.physical :
    (s.tower P w p lγ cells size pA).Physical k 1 s.quotient :=
  s.input.single P w s.quotient s.east s.north p lγ cells size pA

variable {N₀ M₀ T₀ i : ℕ} {τ : LiftTower N₀ M₀ T₀ N M T}

/-- The only match between successive levels is the pair of accumulated
axes on the common intermediate mesh. -/
theorem GridStep.extend (h : τ.Physical k i s.input.grids.child) :
    (τ.thenLift (s.tower P w p lγ cells size pA)).Physical k (i+1) s.quotient :=
  h.snoc P w s.input s.quotient s.east s.north p lγ cells size pA

end KSVacuum.Haar.Forest.Rect.Mesh
