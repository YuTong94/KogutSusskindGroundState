import KSVacuum.RootedJetJoined
import KSVacuum.RootedJetResponseTower

/-!
# Control of the true intermediate directions and the gradient action on replicas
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

def Gauge : Prop := ∀ j, PreservesGradients (τ.lift j)

def Directions (D : ℝ) : Prop :=
  ∀ j v a, ‖τ.lift j (boxDirection _ _ _ j v a)‖ ≤ D

omit [NeZero n'] [NeZero m'] [NeZero l'] [NeZero N] [NeZero M] [NeZero T]
  [NeZero n] [NeZero m] [NeZero l] in
theorem Gauge.thenLift (u : τ.Gauge) (w : σ.Gauge) : (τ.thenLift σ).Gauge := by
  intro j φ e
  obtain ⟨ψ,v,q⟩ := w j φ e
  obtain ⟨χ,r,t⟩ := u j ψ v
  refine ⟨χ,r,?_⟩
  change τ.lift j (colourField (σ.lift j _)) = _
  rw [q,t]

variable (a₀ : τ.Bounds β E) (b₀ : σ.Bounds β E)
  (p : 0 < μ) (q : μ ≤ β/2/2/2) {D : ℝ} (b : σ.Directions D) (e : τ.Gauge)

include a₀ b₀ p q b e in
omit [NeZero n'] [NeZero m'] [NeZero l'] in
theorem matrix_error (j : ℕ) :
    |(τ.thenLift σ).matrix j x i a - rowCompose (τ.matrix j x) (σ.matrix j (τ.parent x)) i a| ≤
      truncationPrice μ D * exp (-(μ/2)*j) * (exp (μ*slotDistance x i/τ.pitch) *
        (Local.amplitude (rowBase E μ) τ.pitch * (1+(slotDistance x i:ℝ))^2)) := by
  let Y := boxDirection (repeatAt n' j) (repeatAt m' j) (repeatAt l' j) j (σ.parent (τ.parent x)) a
  exact joined_error (τ.parent x) (σ.lift j Y) ((b₀ j).skew Y) (replica_fits j) x i (τ.lift j)
    p q (b j _ _) (a₀ j) (e j) (τ.projects j x)

end LiftTower

end KSVacuum.Haar.Forest.Rect.Mesh
