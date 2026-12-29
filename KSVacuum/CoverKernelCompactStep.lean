import KSVacuum.CoverKernelCompactLocal
import KSVacuum.CoverKernelCompactBands
import KSVacuum.CoverKernelCompactDescent
import KSVacuum.CoarseFrameBandSchedule
import KSVacuum.RootedJetGridIteration

/-!
# One-step laws give comparison of the actual history kernels
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ a C d b : ℝ}
  {z : ℕ → ℝ} {G : Entries} (t : GridRun X Y c B β n)
  (target : t.Iterates G α A 1 z) (source : t.Iterates G α A ρ z)

local notation "W₀" => fun i => Band.width a (z i)

def bandLoss (C d : ℝ) (z : ℕ → ℝ) (i : ℕ) :=
  C * (t.level (i+1)).sites * (z i^4 + Scales.tail d (z i))

theorem compare_locally (p : 0 ≤ a)
    (time : ∀ i, ∀ h : i < n, ∀ u, (t.move i h).P.time.axis.t u = u*(t.move i h).k)
    (room : ∀ i, ∀ h : i < n, (t.move i h).Room α A (z i))
    (bands : ∀ i, ∀ h : i < n, Band.Room (t.move i h).k (t.level i).T (t.level (i+1)).T
      (Band.width a (z i)) (Band.width a (z (i+1))) (Band.pad a (z i)))
    (locality : ∀ i, ∀ h : i < n, LocalBand (t.move i h).w α A B β ρ a C d (z i)) :
    t.Comparison target.steps source.steps (t.band W₀ false) (t.band W₀ true)
      (t.bandLoss C d z) := by
  intro i hi x hx y hy u hu e₁ e₂
  rw [target.steps.spacing i hi] at hx hy hu
  have v := target.valid i hi.le
  exact locality i hi (U := t.level i) (V := t.level (i+1))
    (t.move i hi).P (t.move i hi).step (t.move i hi).time (time i hi) (room i hi)
    v.2 v.1.classical (target.steps.step i hi) (source.steps.step i hi)
    (bands i hi) (Band.pad_ge p _) x hx y hy u hu e₁ e₂

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
