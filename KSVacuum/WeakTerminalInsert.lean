import KSVacuum.WeakTerminalAction
import KSVacuum.WeakTerminalRestore
import KSVacuum.WeakTerminalTest

/-!
# Disintegration of the restricted insertion over the closing holonomy
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

variable {M : ℕ} (r : Plan L M) {x J δ α : ℝ} (D : RestrictedAction (Bond L n) x J)

def raw (δ α : ℝ) := (passes hl r x).indicator fun U =>
  D.density U * Terminal.tilt hl r δ x α U

def sample (δ α : ℝ) := (passes hl r x).indicator fun U =>
  averaged hl D U * Terminal.tilt hl r δ x α U

theorem raw_meas (δ α : ℝ) : Measurable (raw hl r D δ α) :=
  (D.meas.mul (Terminal.tilt_measurable hl r δ x α)).indicator (passes_meas hl r x)

theorem sample_meas (δ α : ℝ) : Measurable (sample hl r D δ α) :=
  ((averaged_meas hl D).mul (Terminal.tilt_measurable hl r δ x α)).indicator
    (passes_meas hl r x)

theorem raw_int (hx : 0 < x) (hd : 0 < δ) (ha : 0 ≤ α) :
    Integrable (raw hl r D δ α) (product probability (Bond L n)) := by
  refine (integrable_const (exp J)).mono' (raw_meas hl r D δ α).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun U => ?_
  by_cases e : U ∈ passes hl r x
  · rw [raw,Set.indicator_of_mem e,norm_mul,Real.norm_of_nonneg (D.bounds _).1,
      Real.norm_of_nonneg (Terminal.tilt_range hl r U hx hd ha).1]
    exact (mul_le_of_le_one_right (D.bounds _).1
      (Terminal.tilt_range hl r U hx hd ha).2).trans (D.bounds U).2
  rw [raw,Set.indicator_of_notMem e,norm_zero]
  exact (exp_pos _).le

theorem sampled_average (δ α : ℝ) (U : Terminal L n) :
    (∫ b, raw hl r D δ α (act hl U (gauges hl b)) ∂DataLaw L n) = sample hl r D δ α U := by
  by_cases e : U ∈ passes hl r x
  · have t (b : Data L n) := (passes_act hl r x U (gauges hl b)).mpr e
    simp only [raw,sample,Set.indicator_of_mem e,Set.indicator_of_mem (t _),tilt_act,
      integral_mul_const,averaged]
  have t (b : Data L n) := mt (passes_act hl r x U (gauges hl b)).mp e
  simp only [raw,sample,Set.indicator_of_notMem e,Set.indicator_of_notMem (t _),integral_zero]

include hn in
theorem disintegrate (hx : 0 < x) (hd : 0 < δ) (ha : 0 ≤ α) :
    (∫ U in passes hl r x, D.density U * Terminal.tilt hl r δ x α U
      ∂product probability (Bond L n)) =
    ∫ Ω, ∫ v, sample hl r D δ α (assemble hl Ω v) ∂ValuesLaw hl n ∂probability := by
  let μ := (DataLaw L n).prod (probability.prod (ValuesLaw hl n))
  let F := raw hl r D δ α
  have m := restore_law hl hn
  have t : Integrable (fun y => F (restore hl y)) μ := by
    apply (integrable_map_measure (raw_meas hl r D δ α).aestronglyMeasurable
      m.measurable.aemeasurable).mp
    rw [m.map_eq]
    exact raw_int hl r D hx hd ha
  rw [← integral_indicator (passes_meas hl r x)]
  change (∫ U, F U ∂product probability (Bond L n)) = _
  rw [← m.map_eq,integral_map m.measurable.aemeasurable
    (raw_meas hl r D δ α).aestronglyMeasurable,integral_prod_symm _ t,
    integral_prod _ t.integral_prod_right]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun Ω => ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v => sampled_average hl r D δ α (assemble hl Ω v)

end KSVacuum.Weak.TerminalChart
