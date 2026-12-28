import KSVacuum.UnpinnedHistory

/-!
# Integrating against the one regular Haar density
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator

variable {N L M m n : ℕ} {x c α δ t U Y : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

namespace Problem
open TimeRing

variable {b : Problem N m} {s : Split m b.hm N b.x} {hd : 0 < δ}

namespace History
variable (a : History b s p n hd)

theorem regular_integral {F : Terminal s.L n → ℝ} (hF : Measurable F) :
    (∫ z in a.good, F (a.last z) ∂a.μ) =
      exp a.C * ∫ y, a.f y * F y ∂product probability (Bond s.L n) := by
  rw [← integral_map a.meas.aemeasurable hF.aestronglyMeasurable,a.regular,
    integral_withDensity_eq_integral_toReal_smul
      (a.density.const_mul (exp a.C)).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le (a.range y).1),smul_eq_mul,mul_assoc]

theorem regular_mass :
    a.μ.real a.good = exp a.C * ∫ y, a.f y ∂product probability (Bond s.L n) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    a.regular_integral (measurable_const (a := (1:ℝ)))

def pinned (α : ℝ) (y : Terminal s.L n) := a.f y * Terminal.tilt s.pos s.coarse δ b.x α y

theorem regular_pin (α : ℝ) :
    (∫ z in a.good, a.weight α z ∂a.μ) =
      exp a.C * ∫ y, a.pinned α y ∂product probability (Bond s.L n) := by
  refine Eq.trans ?_ (a.regular_integral (Terminal.tilt_measurable s.pos s.coarse δ b.x α))
  exact setIntegral_congr_fun a.measurable (fun _ hz => a.weight_agrees α hz)

def kept (α : ℝ) := exp a.C * ∫ y in cuts s.coarse (Terminal.spatial s.pos) b.x,
  a.pinned α y ∂product probability (Bond s.L n)

theorem kept_pin (α : ℝ) :
    (∫ z in a.good ∩ cuts s.coarse (fun z => Terminal.spatial s.pos (a.last z)) b.x,
      a.weight α z ∂a.μ) = a.kept α := by
  let D := cuts s.coarse (Terminal.spatial (n := n) s.pos) b.x
  have hD : MeasurableSet D := cuts_measurable _ (Terminal.randomLinks s.pos) _
  have e := a.regular_integral ((Terminal.tilt_measurable s.pos s.coarse δ b.x α).indicator hD)
  have h (y : Terminal s.L n) : a.f y * D.indicator (Terminal.tilt s.pos s.coarse δ b.x α) y =
      D.indicator (a.pinned α) y := by
    by_cases hy : y ∈ D <;> simp [hy,pinned]
  simp_rw [h] at e
  rw [integral_indicator hD] at e
  refine Eq.trans ?_ e
  change (∫ z in a.good ∩ (a.last ⁻¹' D), a.weight α z ∂a.μ) = _
  rw [Set.inter_comm,← Measure.restrict_restrict (a.meas hD),← integral_indicator (a.meas hD)]
  apply setIntegral_congr_fun a.measurable
  intro z hz
  dsimp only
  by_cases hy : a.last z ∈ D
  · rw [Set.indicator_of_mem (show z ∈ a.last ⁻¹' D from hy),Set.indicator_of_mem hy,
      a.weight_agrees _ hz]
  · rw [Set.indicator_of_notMem (show z ∉ a.last ⁻¹' D from hy),Set.indicator_of_notMem hy]

end History
end Problem
end KSVacuum.Physical
