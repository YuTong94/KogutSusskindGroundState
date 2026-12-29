import KSVacuum.CoverKernelSpanResponse
import KSVacuum.CoverKernelSpanPhysical
import KSVacuum.RootedJetResponseTower
import KSVacuum.RootedJetThen

/-!
# Physical response towers are closed under composition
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

include east north

/-- Every replica of the physical response is an initial least lift. -/
theorem StepData.single :
    (P.responseTower w p lγ s.grids.child.east.toRepeats s.grids.child.north.toRepeats
      s.cover s.aspect cells s.rate.positive size pA).Physical k 1 parent := by
  refine ⟨(pow_one k).symm,Tracks.single P east north s.grids.time,?_⟩
  intro j
  exact Lifts.single (s.replica_transition P w parent east north p lγ cells size pA j)

variable {N₀ M₀ T₀ i : ℕ} {τ : LiftTower N₀ M₀ T₀ N M T}

/-- Append the actual response tower without converting intermediate fields
to a tree gauge. Each copy uses the same microscopic periods on both sides. -/
theorem LiftTower.Physical.snoc (h : τ.Physical k i s.grids.child) :
    (τ.thenLift (P.responseTower w p lγ s.grids.child.east.toRepeats s.grids.child.north.toRepeats
      s.cover s.aspect cells s.rate.positive size pA)).Physical k (i+1) parent := by
  constructor
  · change τ.pitch * k = _
    rw [h.pitch,pow_succ]
  · exact h.tracks.snoc P east north s.grids.time
  intro j
  exact Lifts.snoc (s.replica_transition P w parent east north p lγ cells size pA j)
    (h.lifts j)

end KSVacuum.Haar.Forest.Rect.Mesh
