import KSVacuum.RegularUpperWindow

/-!
# Failure of many distinct plaquettes after boundedly many steps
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

namespace GridRun
variable {t : GridRun X Y c B β n} (s : t.WithMoments G α A ρ z)
  {κ : (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) →
    (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) → ℝ}
  (heat : MicroSlice.Controlled (z 0) c κ) (m : Measurable (Function.uncurry κ))
  (d : 0 ≤ H) (h : (t.level 0).InitialEstimate ρ (z 0) G R H (MicroSlice.density κ))
  (offset : baseScalar (z 0) c * (t.level 0).sites - R ≤
    L * (t.level 0).sites * log (2 / z 0))
include s heat m d h

include offset

/-- The bounded-step lemma, with no earlier cut when the initial level is reached. -/
theorem WithMoments.many (u : t.Uses W) (b : i ≤ n) (hρ : 0 < ρ) (p : 0 < B)
    (v : ManyReady W r α A B β ρ c H L (z i))
    {D : Set (t.level 0).Links}
    (forced : ∀ x ∈ D, (t.level i).many ρ (z i) (t.historyField i b x)) :
    (t.level 0).law (MicroSlice.density κ) (D ∩ t.earlier z ρ r i b) ≤
      historyExp (-(manyRate W r ρ c B) * (t.level i).tiles * z i ^ (-Scales.q)) := by
  have hc := (t.trace_data s.nonempty (Nat.zero_le n)).aspect
  have q := (t.level i).tiles_pos
  have hz := t.positive s.iterates.steps.spacing s.initial b
  have gain {g : ℝ} (w : manyRate W r ρ c B ≤ g) :
      historyExp (-g * (t.level i).tiles * z i ^ (-Scales.q)) ≤
        historyExp (-(manyRate W r ρ c B) * (t.level i).tiles * z i ^ (-Scales.q)) := by
    rw [historyExp_le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg w) q.le) (rpow_nonneg hz.le _)
  unfold earlier
  split
  · rename_i early
    rw [Set.inter_univ]
    exact (t.from_zero u s.iterates.steps.spacing s.initial b early hρ
      (exponent_pos hc) v.2 forced (s.unrestricted heat m d h offset)).trans
        (gain (min_le_right _ _))
  exact (s.bounded_steps u b (MicroSlice.density_measurable m) d h hρ p v.1 forced).trans
    (gain (min_le_left _ _))

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
