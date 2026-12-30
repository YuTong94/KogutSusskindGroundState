import KSVacuum.WeakSymbolSlot
import KSVacuum.WeakGaussianConcrete
import KSVacuum.WeakQuotientScheduled
import KSVacuum.CoverKernelRunBoxStep

/-!
# The short physical mesh supplies the stencil at every clock multiple
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Weak.Gaussian.Cells CircleLog CircleLog.Probe TreeChart

namespace FreeStep
variable (s : FreeStep) (e : 2 ∣ s.parent) {k : ℕ} (hk : 0 < k)

theorem time_knots (i : ℤ) :
    (s.geometry e hk).time.axis.t i = i*s.pitch :=
  straight_axis (s.clock_pos hk) (s.clock_even k) s.large rfl i

theorem ordinary_time : Linearized.Ordinary (s.geometry e hk).time :=
  straight_ordinary (s.clock_pos hk) (s.clock_even k) s.large rfl

theorem pairs : s.parentClock k = k*s.cells*2 := by rw [parentClock]; ring

/-- Two parent planes, even when the actual integration uses more. -/
def pairMesh : Mesh s.pitch s.child s.child (2*s.pitch) s.parent s.parent 2 :=
  (s.geometry e one_pos).pairedTime ((s.geometry e one_pos).paired_axis
    (s.time_knots e one_pos) (s.ordinary_time e one_pos))

theorem short_tiles : MeshTiling (s.geometry e one_pos) (s.geometry e hk) := by
  have a : s.parentClock 1 ∣ s.parentClock k := by
    rw [parentClock,parentClock,one_mul]
    exact dvd_mul_left _ _
  exact ⟨⟨dvd_refl _,dvd_refl _,a⟩,⟨dvd_refl _,dvd_refl _,mul_dvd_mul_right a _⟩,
    rfl,rfl,ordinary_axis (s.ordinary_time e hk) (s.ordinary_time e one_pos)
      (fun i => (s.time_knots e hk i).trans (s.time_knots e one_pos i).symm)⟩

theorem pair_tiles : MeshTiling (s.pairMesh e) (s.geometry e hk) :=
  ((s.geometry e one_pos).paired_tiling ((s.geometry e one_pos).paired_axis
    (s.time_knots e one_pos) (s.ordinary_time e one_pos))).trans (s.short_tiles e hk)

theorem short_pairs : s.parentClock 1 = s.cells * 2 := by
  rw [s.pairs,one_mul]

variable [NeZero s.child] [NeZero s.parent] [NeZero s.pitch] [NeZero (s.parentClock 1)]

def stencil : Index → (s.pairMesh e).Residual × ℤ → ℝ :=
  unwound (s.pair_tiles e one_pos) s.short_pairs s.period (window s.pitch_pos)

theorem physical_stencil (big : 8 < s.cells) :
    Stencil (@root s.child s.child (2*s.pitch)) (s.stencil e)
      (stencilPrice (window s.pitch_pos)) 5 :=
  concrete (s.pair_tiles e one_pos) s.short_pairs s.period (s.time_knots e one_pos)
    (window s.pitch_pos) big rfl

end FreeStep

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
