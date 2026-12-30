import KSVacuum.WeakGaussianTwisted
import KSVacuum.CoverKernelLayerAmount
import KSVacuum.WeakSymbolTransport

/-!
# Physical image identity in the quotient ordering of a scheduled step
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Weak.Gaussian.Cells CircleLog CircleLog.Probe TreeChart
variable (s : FreeStep) (e : 2 ∣ s.parent) {k : ℕ} (hk : 0 < k)
  {c B β : ℝ} {U V : Sheet c} {N : ℕ} [NeZero N]

/-- The numbered Hessian at any clock multiple is the free quadratic
response of the very same chart used for the quotient Jacobian. -/
theorem actual_winding (a : Across s.child s.parent s.pitch N U V B β)
    (large : s.LargeEnough B β) (Ω : GroupQ) : s.Winding e hk U Ω := by
  let : NeZero s.child := ⟨s.child_pos.ne'⟩
  let : NeZero s.parent := ⟨s.pos.ne'⟩
  let : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  let : NeZero (s.parentClock 1) := ⟨(s.clock_pos one_pos).ne'⟩
  let : NeZero (s.parentClock k) := ⟨(s.clock_pos hk).ne'⟩
  have b : 8 < s.cells := lt_of_lt_of_le (by decide : 8 < 16) large.1
  have j := (s.grid_transition e hk a).input
  have v := j.grids.child.east.toRepeats
  have r := Nat.mul_pos hk s.period
  intro y
  have t := twisted_energy (s.pair_tiles e one_pos) s.short_pairs s.period
    (s.time_knots e one_pos) (window s.pitch_pos) b rfl (s.pair_tiles e hk)
    (s.short_tiles e hk) s.pairs r (s.time_knots e hk)
    (s.geometry_aligned e hk) Ω (s.ordering e hk) y
    (pull (s.numbering (s.pairMesh e)) y) (s.ordering_apply e hk y)
    v v j.cover j.aspect U.form
  have h := numbered_image (s.numbering (s.pairMesh e)) (s.physical_stencil e b)
    (j.assignment _ U.form) (j.exponent _) r (rotation Ω) y
  exact h.trans (congrArg (fun x : ℝ => 2*x) t.symm)

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
