import KSVacuum.CompactSliceBudget
import KSVacuum.CoverKernelCompactBare
import KSVacuum.CoverKernelFineCompactLaw

/-!
# The remaining comparison on the shorter stopping scale
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters

open Physical Uneven.Slab Uneven.Slab.Elliptic FixedStop Real
variable {m N J : ℕ} {c x₀ X x y z ρ ε C : ℝ} (p : Parameters m c)
variable {p} {s : p.Cutoffs x₀ X J ρ}
open MeasureTheory Microscopic Projection

namespace Cutoffs
variable (s) [NeZero N] (a : s.Sample N x) (hN : 2 ≤ N) (hm : 1 < m)

def Second (w : Bands.Costs) : Prop :=
  ∃ (H : Set (Fine N 2 a.lift.inside)) (h : MeasurableSet H),
    let ν := fineLaw hN hm a.positive (le_refl 0)
      (Slices.micro_pos (N := N) p.time) 2 a.lift.inside
    ν.real Hᶜ ≤ ν.real Set.univ * (p.loss X J ρ * s.z) ∧
    Nonempty (GeneralReference (ends (hm := hm) hN a.positive
      (Slices.micro_pos (N := N) p.time) a.time (a.lift.duration a.positive) h) w)

end Cutoffs

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters
