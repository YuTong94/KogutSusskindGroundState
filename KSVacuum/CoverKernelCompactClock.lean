import KSVacuum.CoverKernelCompactDuration
import KSVacuum.RegularUpperPressureKernel

/-!
# The exact spectral mass at each compact stopping time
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
variable [NeZero N] (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (p : 2 ≤ r)
  {B β : ℝ} (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "P₀" => s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)
local notation "T₀" => RunPlan.run (s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)) h.time sf r₀ small
local notation "z₀" => spacing m (firstPitch m N) (x/N)

def record : Projection.Fine N r s.inside ≃ᵐ ((T₀).level 0).Links :=
  letI : NeZero (r*k*firstPitch m N*m^a.j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos (P₀).l_pos (P₀).n_pos) (pow_pos a.m_pos a.j)).ne'⟩
  Slices.flatten N (s.flatten_count r)

variable (hN : 2 ≤ N) (hm : 1 < m) (walk : 36*(x/N*c) ≤ 1)
local notation "L₀" => Projection.fineLaw hN hm (h.start.trans_le l₀) (le_refl 0)
  (Slices.micro_pos (N := N) h.time) r s.inside
include walk

theorem measured :
    MeasurePreserving (s.record h p sf r₀ small) L₀
      (((T₀).level 0).haar.withDensity (((T₀).level 0).kernelDensity (x/N))) := by
  let : NeZero r := ⟨(lt_of_lt_of_le (by decide : 0 < 2) p).ne'⟩
  let : NeZero (r*k*firstPitch m N*m^a.j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos (P₀).l_pos (P₀).n_pos) (pow_pos a.m_pos a.j)).ne'⟩
  refine physical_record hN hm (h.start.trans_le l₀) h.time walk (s.flatten_count r) ?_
  rw [s.flatten_count]
  exact p.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem spectral :
    ((T₀).level 0).kernelMass (x/N) =
      (physicalProblem hN hm (h.start.trans_le l₀) (le_refl 0)).spectrum.Z (r*t/x) := by
  have w := s.measured h l₀ p sf r₀ small hN hm walk
  have f := Projection.fine_mass hN hm (h.start.trans_le l₀) (le_refl 0)
    (Slices.micro_pos (N := N) h.time) p s.inside
  rw [s.duration (h.start.trans_le l₀),← mul_div_assoc] at f
  refine Eq.trans ?_ f
  rw [GridLevel.kernelMass,GridLevel.partition,← MeasureTheory.setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ,← w.map_eq,
    Measure.map_apply w.measurable MeasurableSet.univ,Set.preimage_univ]
  rfl

end FixedStop.Clock

end KSVacuum.Haar.Forest.Rect.Mesh
