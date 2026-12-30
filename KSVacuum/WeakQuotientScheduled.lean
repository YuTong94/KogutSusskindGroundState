import KSVacuum.WeakQuotientAxes
import KSVacuum.CoverKernelLayerCount
import KSVacuum.CoverKernelRunMesh

/-!
# The canonical weak mesh of an actual scheduled reduction
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open KSVacuum.QuotientVolume KSVacuum.QuotientVolume.Torus
variable (s : FreeStep) {k : ℕ}

theorem division : KSVacuum.Grid s.child s.parent := ⟨s.pos,s.child_ge⟩

theorem clock_pos (hk : 0 < k) : 0 < s.parentClock k :=
  Nat.mul_pos hk (Nat.mul_pos (by decide) s.period)

theorem clock_even (k : ℕ) : 2 ∣ s.parentClock k :=
  dvd_mul_of_dvd_right (dvd_mul_right _ _) _

def spatialPartition (e : 2 ∣ s.parent) : Partition s.pitch s.child s.parent :=
  ofGrid s.division s.ratio e s.large

def geometry (e : 2 ∣ s.parent) (hk : 0 < k) :
    Mesh s.pitch s.child s.child (s.parentClock k * s.pitch)
      s.parent s.parent (s.parentClock k) :=
  ⟨s.spatialPartition e,s.spatialPartition e,
   straight (s.clock_pos hk) (s.clock_even k) s.large rfl⟩

theorem geometry_aligned [NeZero s.parent] [NeZero (s.parentClock k)]
    (e : 2 ∣ s.parent) (hk : 0 < k) : Aligned (s.geometry e hk) :=
  aligned_of_knots s.division.knot_zero s.division.knot_zero
    (straight_axis (s.clock_pos hk) (s.clock_even k) s.large rfl)

theorem plan_even {N q l m n j i : ℕ} (a : RunPlan N q l m n j) (p : i ≤ j) :
    2 ∣ (a.freeStep i p).parent := dvd_mul_of_dvd_left a.spatial _

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
