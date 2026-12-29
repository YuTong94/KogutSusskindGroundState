import KSVacuum.CoverKernelSpanCopies
import KSVacuum.CoverKernelSpanLifts
import KSVacuum.CoverKernelSpanStrips
import KSVacuum.RootedJetTower

/-!
# Uniform tower bounds from actual finite least lifts
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized Linearized.Span
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid PeriodicGrid.Forms
variable {k n m l N M T X Y d : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β : ℝ}
variable [NeZero l] {r i : ℕ} {u v : AxisMap r}
  {parent : PeriodicGrid.Family u v n m X Y c B β}

/-- Every member of a tower is the indicated sequence of physical lifts on
the same copy of the microscopic rectangle. -/
structure LiftTower.Physical (τ : LiftTower N M T n m l) (k i : ℕ)
    (parent : PeriodicGrid.Family u v n m X Y c B β) : Prop where
  pitch : τ.pitch = k^i
  tracks : Tracks u v τ.pitch τ.parent
  lifts : ∀ j, Lifts (X*replicaFactor j) (Y*replicaFactor j) k c B β
    (copied_family parent (replicaFactor j) (replicaFactor j)) i (τ.owner j) (τ.lift j)

/-- One and the same weighted curl constant for every finite box and every
number of transitions. -/
theorem LiftTower.Physical.bounds {τ : LiftTower N M T n m l}
    (h : τ.Physical k i parent) : τ.Bounds β (cost29 B β) := by
  intro j
  rw [h.pitch]
  exact (h.lifts j).bound

theorem LiftTower.Physical.card {τ : LiftTower N M T n m l}
    (h : τ.Physical k i parent) (z : Exhaustion.Energy.Lattice)
    (s : Finset Exhaustion.Energy.Lattice) (hs : ∀ x ∈ s, τ.parent x = z) :
    (s.card:ℝ) ≤ 9 * (τ.pitch:ℝ)^3 :=
  h.tracks.card z s hs

end KSVacuum.Haar.Forest.Rect.Mesh
