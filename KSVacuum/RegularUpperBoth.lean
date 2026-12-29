import KSVacuum.RegularUpperMicroscopic
import KSVacuum.RegularUpperMany

/-!
# Both Wilson moment estimates under the same microscopic law
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

open Physical.PW.Micro MicroSlice

def microCost (α A B β H L : ℝ) :=
  microBudget α A (rateOf β) (matrixPrice B β) H L

namespace GridRun
variable {t : GridRun X Y c B β n} (s : t.WithMoments G α A ρ z)
  {κ : (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) →
    (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) → ℝ}
  (heat : MicroSlice.Controlled (z 0) c κ) (m : Measurable (Function.uncurry κ))
  (d : 0 ≤ H) (h : (t.level 0).InitialEstimate ρ (z 0) G R H (MicroSlice.density κ))
  (offset : baseScalar (z 0) c * (t.level 0).sites - R ≤
    L * (t.level 0).sites * log (2 / z 0))
include s heat m d h

theorem WithMoments.probability :
    IsProbabilityMeasure ((t.level 0).law (MicroSlice.density κ)) := by
  have f := t.trace_data s.nonempty (Nat.zero_le n)
  have g := s.ready 0 (Nat.zero_le n)
  exact GridLevel.InitialEstimate.probability heat s.initial f.aspect h m s.power g.1
    (s.iterates.valid 0 (Nat.zero_le n)).2 f.positive f.assignment g.2.1 d

include offset in
theorem WithMoments.unrestricted :
    (∫⁻ x, (t.level 0).tilt (exponent c) (z 0) x ∂(t.level 0).law (MicroSlice.density κ)) ≤
      historyExp (microCost α A B β H L * (t.level 0).sites * log (2 / z 0)) := by
  have f := t.trace_data s.nonempty (Nat.zero_le n)
  have g := s.ready 0 (Nat.zero_le n)
  exact GridLevel.InitialEstimate.microscopic heat s.initial f.aspect h m s.power g.1
    (s.iterates.valid 0 (Nat.zero_le n)).2 f.positive f.assignment g.2.1 d offset

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
