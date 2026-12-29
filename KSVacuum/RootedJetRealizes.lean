import KSVacuum.RootedJetCombineLimit
import KSVacuum.RootedJetCombine

/-!
# Physical realization of the composition of countable transfers
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T n m l k : ℕ} {β E μ C : ℝ}
  (x v : Energy.Lattice) (i a : Series.Slot)
variable {n' m' l' : ℕ} (τ : LiftTower N M T n m l) (σ : LiftTower n m l n' m' l')
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']

namespace LiftTower
variable {τ : LiftTower N M T n m l} {σ : LiftTower n m l n' m' l'}
  {R S : CoverTransfer}

/-- A single family of lifts realizes both the ancestor map and the row on each root. -/
structure Realizes (τ : LiftTower N M T n m l) (R : CoverTransfer) : Prop where
  pitch : R.pitch = τ.pitch
  parent : R.parent = τ.parent
  row : R.row = τ.limitRow

variable (f : τ.Realizes R) (g : σ.Realizes S)
  (h : τ.Bounds β E) (w : σ.Bounds β E) (p : 0 < μ) (q : μ ≤ β/2/2/2)
  {D : ℝ} (b : σ.Directions D) (e : τ.Gauge)

include f g h w p q b e in
theorem Realizes.combine : (τ.thenLift σ).Realizes (R.combine S) := by
  constructor
  · change R.pitch * S.pitch = ((τ.pitch * σ.pitch : ℕ):ℝ)
    rw [f.pitch,g.pitch,Nat.cast_mul]
  · change S.parent ∘ R.parent = σ.parent ∘ τ.parent
    rw [f.parent,g.parent]
  · funext x
    change rowCompose (R.row x) (S.row (R.parent x)) = _
    rw [f.row,g.row,f.parent,combine_limit x h w p q b e]

end LiftTower

end KSVacuum.Haar.Forest.Rect.Mesh
