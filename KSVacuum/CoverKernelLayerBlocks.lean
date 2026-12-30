import KSVacuum.CoverKernelLayerSheets
import KSVacuum.WeakSymbolPhysical
import KSVacuum.WeakMaxwellSizes

/-!
# The uniform list of numbered physical Hessians on all the actual grids
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
variable {c B β : ℝ} {X N q l m n j i : ℕ}

open CircleLog CircleLog.Probe Weak.Gaussian.Cells

def symbolRate (β : ℝ) := Weak.Gaussian.Cells.rate (rateOf β)
def symbolPrice (m : ℕ) (B β : ℝ) :=
  price (rateOf β) (matrixPrice B β) (FreeStep.slotBudget (m^2)) 5
def symbolGap (m : ℕ) (B : ℝ) := floorBound (m^2) B
def symbolTop (m : ℕ) (B β : ℝ) := max (symbolGap m B) (symbolPrice m B β)

namespace FreeStep
variable (s : FreeStep) (e : 2 ∣ s.parent) {U V : Sheet c}

def onSheet (U : Sheet c) : Kernel (Fin s.size) :=
  let : NeZero s.child := ⟨s.child_pos.ne'⟩
  let : NeZero s.parent := ⟨s.pos.ne'⟩
  let : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  let : NeZero (s.parentClock 1) := ⟨(s.clock_pos one_pos).ne'⟩
  s.physicalKernel e U.form

theorem onSheet_bound [NeZero X] (a : Across s.child s.parent s.pitch X U V B β)
    (h : s.pitch ≤ m^2) (big : 8 < s.cells) :
    Fiber (symbolRate β) (symbolPrice m B β) (symbolGap m B) (symbolTop m B β)
      (complexKernel (s.onSheet e U)) := by
  let : NeZero s.child := ⟨s.child_pos.ne'⟩
  let : NeZero s.parent := ⟨s.pos.ne'⟩
  let : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  let : NeZero (s.parentClock 1) := ⟨(s.clock_pos one_pos).ne'⟩
  have u := (s.grid_transition e one_pos a).input
  exact s.physical_fiber e U.form u.grids.child.east.toRepeats u.cover u.aspect
    (u.exponent _) u.rate.positive h (u.assignment _ U.form) big

end FreeStep

def Sized (a : RunPlan N q l m n j) (B β : ℝ) :=
  ∀ i (h : i ≤ j), (a.freeStep i h).LargeEnough B β

abbrev ScheduledBlocks (a : RunPlan N q l m n j) (B β : ℝ) :=
  a.Blocks (symbolRate β) (symbolPrice m B β) (symbolGap m B) (symbolTop m B β)

variable (a : RunPlan N q l m n j) [NeZero N]
  (hc : 0 < c) (sf : scale c ≤ B) (r : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

def blocks (u : a.Sized B β) : a.ScheduledBlocks B β where
  H i h := (a.freeStep i h).onSheet (FreeStep.plan_even a h)
    (a.sheet hc sf r small (i+1))
  bound i h := (a.freeStep i h).onSheet_bound (FreeStep.plan_even a h)
    (a.across hc sf r small h) (a.pitch_le h) (lt_of_lt_of_le (by decide) (u i h).1)

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
