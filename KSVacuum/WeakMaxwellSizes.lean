import KSVacuum.WeakMaxwellSource
import KSVacuum.WeakQuotientScheduled

/-!
# A single finite-size hypothesis works for every repeated clock
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open Atlas Linearized Hessian TreeChart TreeChart.Series TreeChart.Twisted
open Uneven Uneven.Slab Uneven.Slab.Elliptic Exhaustion.Energy.Flow
variable (s : FreeStep) {k p q X Y : ℕ} {g f : AxisMap p} {u v : AxisMap q} {c B β : ℝ}

/-- The hypothesis only tests the shortest temporal quotient. -/
def LargeEnough (B β : ℝ) :=
  16 ≤ s.cells ∧ FitsWindow s.parent s.parent (s.parentClock 1)
    (depthAt (window s.pitch_pos) 1 1 (rateOf β) (matrixPrice B β) B)

theorem LargeEnough.repeat (h : s.LargeEnough B β) (hk : 0 < k) :
    FitsWindow s.parent s.parent (s.parentClock k)
      (depthAt (window s.pitch_pos) 1 1 (rateOf β) (matrixPrice B β) B) := by
  refine ⟨h.2.1,h.2.2.1,h.2.2.2.trans_le ?_⟩
  exact Nat.mul_le_mul_right _ hk

variable [NeZero X] [NeZero Y] [NeZero s.child] [NeZero s.parent]
  [NeZero s.pitch] [NeZero (s.parentClock k)]

theorem exists_periodic (e : 2 ∣ s.parent) (hk : 0 < k)
    (grid : (s.geometry e hk).GridStep g f u v X Y c B β)
    (r : s.LargeEnough B β) (D : Responses g f c) (E : Responses u v c) :
    ∃ C, PeriodicStep (s.geometry e hk) D E C :=
  ⟨_,periodic_step (s.geometry e hk) grid (window s.pitch_pos) one_pos zero_le_one
    (r.repeat s hk) D E⟩

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
