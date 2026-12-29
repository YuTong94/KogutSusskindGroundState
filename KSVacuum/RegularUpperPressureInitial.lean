import KSVacuum.RegularUpperPressureRounded
import KSVacuum.RegularUpperPressurePositive

/-!
# Pressure at a terminal spacing reached without blocking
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

open TreeChart.RegularAction Physical.PW.Micro MicroSlice
namespace GridLevel
variable (U : GridLevel X Y c B β) (p : 0 < z) (hc : 0 < c) (t : 36*(z*c) ≤ 1)
include p hc t

theorem kernelMass_upper : log (U.kernelMass z) ≤ upperScalar z c * U.sites := by
  have d := density_bound (U := U) (controlled_kernel p hc t) p hc
  have u (x : U.Links) : U.kernelDensity z x ≤ historyExp (upperScalar z c * U.sites) :=
    (d x).trans (historyExp_le.mpr (sub_le_self _
      (div_nonneg (mul_nonneg (exponent_pos hc).le (wilson_nonneg x)) p.le)))
  have j := historyExp_log (density_finite (U := U) (controlled_kernel p hc t) p hc)
    (U.kernelMass_pos p hc t)
  rw [← historyExp_le,kernelMass,kernelDensity,j]
  simpa only [partition,kernelDensity,lintegral_const,measure_univ,mul_one] using lintegral_mono (μ := U.haar) u

variable (a : 0 < α) (u : z ≤ 1) (g : Series.Admissible G α C)
  (q : 0 < γ) (s : Assignment U.D γ J K) (v : MomentReady ρ z)
  (k : 0 ≤ H) (l : 0 ≤ L)
  (h : U.InitialEstimate ρ z G (R * U.sites) H (U.kernelDensity z))
  (e : baseScalar z c * U.sites - R * U.sites ≤ L * U.sites * log (2/z))
include a u g q s v k l h e

theorem kernelMass_initial :
    |log (U.kernelMass z) - R * U.sites| ≤ microBudget α C γ J H L * U.sites * log (2/z) := by
  have i := U.kernelMass_upper p hc t
  have y := U.scalar_allowance p hc v.2.2 e
  have w := h.mass (limit_borel p hc t) a p u g q s v k
  have j := historyExp_log (density_finite (U := U) (controlled_kernel p hc t) p hc)
    (U.kernelMass_pos p hc t)
  have x : R * U.sites - (H + upperPrice α C γ J + 3 * ballPrice ballChart) *
      U.sites * log (2/z) ≤ log (U.kernelMass z) := by
    rw [← historyExp_le,kernelMass,kernelDensity,j]
    exact w
  have d := mul_nonneg U.sites_nonneg (zero_le_one.trans v.2.2)
  have m := ballPrice_pos ballChart
  have n := upperPrice_nonneg α C γ J
  rw [abs_le,microBudget]
  constructor
  · linarith only [x,mul_nonneg (show 0 ≤ L + 2 * |log prefactor| by positivity) d]
  · linarith only [i,y,mul_nonneg
      (show 0 ≤ H + upperPrice α C γ J + 3 * ballPrice ballChart by positivity) d]

theorem pressure_initial :
    |pressure U.N U.M U.T z c - R / (c*z^3)| ≤
      pressureRadius (microBudget α C γ J H L) c z := by
  have w : (U.N*z)*(U.M*z)*(U.T*(c*z)) = U.sites * (c*z^3) := by
    rw [U.site_count]
    ring
  have b := pressure_normalize U.sites_pos hc p w
    (U.kernelMass_initial p hc t a u g q s v k l h e)
  rw [show R * U.sites / (U.N*z*(U.M*z)*(U.T*(c*z))) = R / (c*z^3) by
    rw [w,← div_div,mul_div_cancel_right₀ _ U.sites_pos.ne']] at b
  exact b

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
