import KSVacuum.CoverKernelFineBox
import KSVacuum.CoverKernelFineEnds

/-!
# The same manuscript prefix at one and two rounded periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

variable {N m : ℕ} {hm : 1 < m} {x c : ℝ} (g : Weak.Split m hm N x)
  (θ : Oscillator.Threshold)

theorem scheduled_pair (large : 100 ≤ m) (hc : 0 < c) (hx : 0 < x)
    (room : FineRoom m x) (size : (m:ℝ)^2*Weak.R x^2 ≤ N) :
    ∃ j, ScheduledRun g (θ.periods (c*g.b/x)) (firstPitch m N) j ∧
      ScheduledRun g (2*θ.periods (c*g.b/x)) (firstPitch m N) j := by
  have d := (show 2 ∣ 32 by decide).trans g.grid.cut.multiple
  obtain ⟨j,_,a,f,_⟩ := of_grid g.grid large room.1 size g.pos d
  have w := schedule_of_grid g.grid large room.1 size f
  refine ⟨j,⟨?_,w,f⟩,⟨?_,w,f⟩⟩
  · simpa only [roundedCount,mul_one] using
      a.with_time θ hc hx g.grid.cut.pos (by decide : 0 < 1)
  simpa only [roundedCount,mul_comm _ 2] using
    a.with_time θ hc hx g.grid.cut.pos (by decide : 0 < 2)

end KSVacuum.Haar.Forest.Rect.Slices
