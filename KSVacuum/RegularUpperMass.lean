import KSVacuum.RegularUpperReady

/-!
# Bounds on total mass before the restricted density is normalized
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

namespace GridLevel
variable {φ : U.Links → ℝ≥0∞} (h : U.Tracked ρ z G S E φ)
  (p : 0 < α) (b : 0 < z) (u : z ≤ 1) (s : Series.Admissible G α C)
  (q : 0 < γ) (a : Assignment U.D γ J K) (v : MomentReady ρ z)

include h p b u s q a

theorem Tracked.mass_upper :
    (∫⁻ x, φ x ∂U.haar) ≤ historyExp (S+E + upperPrice α C γ J * U.sites / z) := by
  have g (x : U.Links) : φ x ≤ historyExp (S+E + upperPrice α C γ J * U.sites / z) := by
    by_cases d : x ∈ U.good ρ z
    · have e : -U.energy G z x ≤ upperPrice α C γ J * U.sites / z :=
        (neg_le_abs _).trans (action_upper p b u s q a x)
      rw [historyExp_add]
      exact (h.interval x d).2.trans (mul_le_mul_right (historyExp_le.mpr e) _)
    rw [h.outside x d]
    exact bot_le
  simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ := U.haar) g

theorem Tracked.mass_finite : (∫⁻ x, φ x ∂U.haar) ≠ ⊤ :=
  ((h.mass_upper p b u s q a).trans_lt (historyExp_ne _).lt_top).ne

include v

theorem Tracked.mass_lower :
    historyExp (S-E - upperPrice α C γ J * U.sites +
      -(3 * ballPrice ballChart) * U.sites * log (2/z)) ≤ ∫⁻ x, φ x ∂U.haar := by
  rw [historyExp_add]
  refine le_trans (mul_le_mul_right (U.smallLinks_mass v b) _) ?_
  rw [← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral (U.smallLinks z) φ)
  apply setLIntegral_mono' (U.smallLinks_measurable z)
  intro x d
  have e : U.energy G z x ≤ upperPrice α C γ J * U.sites :=
    (le_abs_self _).trans (action_link p b u s q a d)
  rw [sub_eq_add_neg (S-E),historyExp_add]
  exact (mul_le_mul_right (historyExp_le.mpr (neg_le_neg e)) _).trans
    (h.interval x (U.smallLinks_good v d)).1

theorem Tracked.mass_pos : 0 < ∫⁻ x, φ x ∂U.haar :=
  (historyExp_pos _).trans_le (h.mass_lower p b u s q a v)

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
