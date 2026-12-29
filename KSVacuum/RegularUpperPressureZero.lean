import KSVacuum.RegularUpperPressureInitial
import KSVacuum.RegularUpperPressureCorrection

/-!
# Uniform pressure from the microscopic lists at both ends of the count range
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

open MicroSlice

namespace GridLevel
variable {X' Y' : ℕ} [NeZero X'] [NeZero Y']
  {U' : GridLevel X' Y' c B β}

structure MicroInput (U : GridLevel X Y c B β) (G : Entries) (R H L ρ z γ J K : ℝ) : Prop where
  assignment : Assignment U.D γ J K
  approximation : U.InitialEstimate ρ z G (R * U.sites) H (U.kernelDensity z)
  offset : baseScalar z c * U.sites - R * U.sites ≤ L * U.sites * log (2/z)

theorem initial_oscillation (d : PlaneTransfers z c) (p : 0 < z) (hc : 0 < c)
    (t : 36*(z*c) ≤ 1) (a : 0 < α) (u : z ≤ 1) (g : Series.Admissible G α C)
    (q : 0 < γ) (v : MomentReady ρ z) (k : 0 ≤ H) (l : 0 ≤ L)
    (s : U.MicroInput G R H L ρ z γ J K)
    (s' : U'.MicroInput G R H L ρ z γ J K)
    {D : PeriodBand} (low : U.N ≤ D.minSide ∧ U.M ≤ D.minSide ∧ U.T ≤ D.minTime)
    (high : D.maxSide ≤ U'.N ∧ D.maxSide ≤ U'.M ∧ D.maxTime ≤ U'.T) :
    D.Oscillates z c (2 * pressureRadius (microBudget α C γ J H L) c z) := by
  have b := abs_le.mp (U.pressure_initial p hc t a u g q s.assignment v k l
    s.approximation s.offset)
  have e := abs_le.mp (U'.pressure_initial p hc t a u g q s'.assignment v k l
    s'.approximation s'.offset)
  have m : Decreasing z c := d.decreasing p hc t
  have f {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T] (h : D.Fits N M T) :
      pressure N M T z c ∈ Set.Icc (pressure U'.N U'.M U'.T z c)
        (pressure U.N U.M U.T z c) :=
    ⟨m (h.2.1.trans high.1) (h.2.2.1.trans high.2.1) (h.2.2.2.trans high.2.2),
      m (low.1.trans h.1.1) (low.2.1.trans h.1.2.1) (low.2.2.trans h.1.2.2)⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ r w
  rw [abs_le]
  constructor <;> linarith only [b.2,e.1,(f r).1,(f r).2,(f w).1,(f w).2]

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
