import KSVacuum.RegularUpperUncut
import KSVacuum.RegularUpperScalar

/-!
# Unrestricted microscopic moment from the local log expansion and the global kernel bound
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {L H R θ D γ J K : ℝ}

open MicroSlice Physical.PW.Micro

def microBudget (α C γ J H L : ℝ) :=
  L + 2 * |log prefactor| + H + upperPrice α C γ J + 3 * ballPrice ballChart

theorem microBudget_pos (u : 0 ≤ H) (d : 0 ≤ L) :
    0 < microBudget α C γ J H L := by
  have e := ballPrice_pos ballChart
  have p := upperPrice_nonneg α C γ J
  unfold microBudget
  positivity

namespace GridLevel
variable {κ : (SpatialEdge U.N U.M → GroupQ) → (SpatialEdge U.N U.M → GroupQ) → ℝ}
  (t : MicroSlice.Controlled z c κ) (b : 0 < z) (hc : 0 < c)
include t b hc

theorem density_bound :
    U.MicroBound (exponent c) z (upperScalar z c) (MicroSlice.density κ) :=
  fun x => t.density_upper x b hc

theorem density_finite :
    U.partition (MicroSlice.density κ) ≠ ⊤ :=
  (density_bound (U := U) t b hc).finite (exponent_pos hc).le b

variable (h : U.InitialEstimate ρ z G R H (MicroSlice.density κ)) (m : Measurable (Function.uncurry κ))
  (p : 0 < α) (u : z ≤ 1) (s : Series.Admissible G α C)
  (q : 0 < γ) (a : Assignment U.D γ J K) (v : MomentReady ρ z) (e : 0 ≤ H)
include h m p u s q a v e

theorem InitialEstimate.probability :
    IsProbabilityMeasure (U.law (MicroSlice.density κ)) :=
  law_probability ((historyExp_pos _).trans_le
    (h.mass (MicroSlice.density_measurable m) p b u s q a v e)) (density_finite t b hc)

theorem InitialEstimate.microscopic
    (r : baseScalar z c * U.sites - R ≤ L * U.sites * log (2/z)) :
    (∫⁻ x, U.tilt (exponent c) z x ∂U.law (MicroSlice.density κ)) ≤
      historyExp (microBudget α C γ J H L * U.sites * log (2/z)) :=
  InitialEstimate.unrestricted (density_bound t b hc) h (MicroSlice.density_measurable m) p b u s q a v e
    (U.scalar_allowance b hc v.2.2 r)

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
