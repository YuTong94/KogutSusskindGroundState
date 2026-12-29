import KSVacuum.RegularActionMoment

/-!
# Pressure from a regular event of probability at least one half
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

open TreeChart.RegularAction

namespace GridLevel
variable {φ : U.Links → ℝ≥0∞}

theorem partition_of_half (p : 0 < U.partition φ) (q : U.partition φ ≠ ⊤)
    {D : Set U.Links} (d : MeasurableSet D) (h : (U.law φ).real Dᶜ ≤ 1/2) :
    U.partition φ ≤ historyExp (log 2) * ∫⁻ x in D, φ x ∂U.haar := by
  have : IsProbabilityMeasure (U.law φ) := law_probability p q
  rw [probReal_compl_eq_one_sub d] at h
  have e : 1 ≤ historyExp (log 2) * U.law φ D := by
    have w : 1 ≤ 2 * (U.law φ).real D := by linarith only [h]
    have v := ENNReal.ofReal_le_ofReal w
    rw [measureReal_def,ENNReal.ofReal_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at v
    rwa [historyExp,exp_log (by norm_num : (0:ℝ) < 2)]
  refine le_trans (le_mul_of_one_le_right bot_le e) (le_of_eq ?_)
  rw [law,_root_.smul_apply,smul_eq_mul,withDensity_apply _ d,mul_left_comm,
    ← mul_assoc (U.partition φ),ENNReal.mul_inv_cancel p.ne' q,one_mul]

theorem Tracked.mass_coercive (h : U.Tracked ρ z G S E φ) (b : 0 < z) (a : 0 ≤ θ)
    (lo : ∀ x ∈ U.good ρ z, θ * wilson x / z - H * U.sites ≤ U.energy G z x) :
    (∫⁻ x, φ x ∂U.haar) ≤ historyExp (S+E + H * U.sites) := by
  refine le_trans (lintegral_mono ?_) (h.tilt_upper lo)
  intro x
  apply le_mul_of_one_le_left bot_le
  have r : historyExp 0 ≤ U.tilt θ z x :=
    historyExp_le.mpr (div_nonneg (mul_nonneg a (wilson_nonneg x)) b.le)
  simpa only [historyExp,exp_zero,ENNReal.ofReal_one] using r

end GridLevel

/-- Price per site of the pressure error, with the halving loss included. -/
def pressureCost (α C γ J H L : ℝ) := momentCost α C γ J H L + |log 2|

theorem pressureCost_pos : 0 < pressureCost α C γ J H L :=
  add_pos_of_pos_of_nonneg (momentCost_pos ..) (abs_nonneg _)

theorem GridLevel.site_one (U : GridLevel X Y c B β) : 1 ≤ U.sites := by
  rw [GridLevel.sites]
  exact_mod_cast (show 1 ≤ Fintype.card (Vert U.N U.M U.T) from Fintype.card_pos)

end KSVacuum.Haar.Forest.Rect.Mesh
