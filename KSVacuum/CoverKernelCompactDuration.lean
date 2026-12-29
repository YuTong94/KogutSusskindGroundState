import KSVacuum.RegularUpperCompactZone
import KSVacuum.CoverKernelFineCompactLaw

/-!
# Exact microscopic duration and period counts at nested compact stops
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical Slices
open RunPlan

namespace FixedStop.Clock

variable {m N k r : ℕ} {x c t x₀ y : ℝ} {a : FixedStop m N x y}
  (s : a.Clock k c t)

/-- Interior time planes between consecutive readouts on the fine law. -/
def inside (_s : a.Clock k c t) : ℕ := k * firstPitch m N * m^a.j - 1

theorem subdivisions : s.inside + 1 = k * firstPitch m N * m^a.j := by
  have q := (s.plan (by decide : 0 < 1)).n_pos
  rw [inside,Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos s.pos q) (pow_pos a.m_pos a.j))]

theorem flatten_count (r : ℕ) :
    r*k * firstPitch m N * m^a.j = r*(s.inside+1) := by
  simp only [s.subdivisions,mul_assoc]

theorem duration (hx : 0 < x) :
    Projection.duration s.inside (c/N) = t/x := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr a.N_pos
  rw [Projection.duration,← Nat.cast_one,← Nat.cast_add,s.subdivisions,
    ← s.eq,← a.last,spacing,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  field_simp

theorem lift_inside {z : ℝ} {d : FixedStop m N x z} (hx : 0 < x) (e : z ≤ y) :
    (s.lift (d := d) hx e).inside = s.inside := by
  have w := a.same_ticks d hx e k 1
  simp only [one_mul] at w
  rw [inside,inside,w]

end FixedStop.Clock

end KSVacuum.Haar.Forest.Rect.Mesh
