import KSVacuum.RootedJetRealizes
import KSVacuum.CoverKernelSpanGrid

/-!
# Realizing every mixed-pitch span with the same circulation constant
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

/-- The underlying rectangular least lifts may have different pitches at
different steps. The final compatible family records the microscopic axes. -/
structure LiftTower.PhysicalSpan (τ : LiftTower N M T n m l)
    (s₀ : PeriodicGrid.Family u v n m X Y c B β) (R : CoverTransfer) : Prop where
  tracks : Tracks u v τ.pitch τ.parent
  lifts : ∀ j, Realized (copied_family s₀ (replicaFactor j) (replicaFactor j))
    τ.pitch (τ.owner j) (τ.lift j)
  gauge : τ.Gauge
  realizes : τ.Realizes R

variable (a : τ.PhysicalSpan s₀ R)

include a

omit [NeZero N] [NeZero M] [NeZero T] in
theorem LiftTower.PhysicalSpan.bounds : τ.Bounds β (PeriodicGrid.cost29 B β) := by
  intro j
  obtain ⟨_,_,_,_,_,_,t⟩ := a.lifts j
  exact t.bound

theorem LiftTower.PhysicalSpan.control (p : 0 < μ) (q : μ ≤ β/2/2/2)
    (z : rowBase (PeriodicGrid.cost29 B β) μ ≤ C) (c₀ : 9 ≤ C) : R.Control C μ := by
  constructor
  · rw [a.realizes.pitch]
    exact_mod_cast (a.bounds 0).large
  · intro v
    rw [a.realizes.pitch]
    refine (a.tracks.card v (R.children v) ?_).trans (mul_le_mul_of_nonneg_right c₀ (by positivity))
    intro x hx
    rw [← a.realizes.parent]
    exact R.mem.mp hx
  · intro x
    rw [a.realizes.pitch,a.realizes.parent,a.realizes.row]
    exact LiftTower.rows x a.bounds p q z

end KSVacuum.Haar.Forest.Rect.Mesh
