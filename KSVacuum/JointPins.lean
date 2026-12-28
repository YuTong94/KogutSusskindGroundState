import KSVacuum.PinLaw

/-!
# Accepted pin laws and the two different one-band marginals

The acceptance can depend on both pin groups. It represents the
conditional probability of all remaining reconstruction tests.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

structure JointPins (μ : Measure I) (ν : Measure J) where
  right : PinLaw ν
  given : J → PinLaw μ
  measurable : Measurable (fun z : I × J => (given z.2).logp z.1)
  pass : I × J → ℝ≥0∞
  test : Measurable pass
  prob : ∀ z, pass z ≤ 1

namespace JointPins
variable (P : JointPins μ ν)

def full (z : I × J) := (P.given z.2).density z.1 * P.right.density z.2

def kept (z : I × J) := P.full z * P.pass z

def law := (μ.prod ν).withDensity P.kept

def first (i : I) := ∫⁻ j, P.kept (i,j) ∂ν

def second (j : J) := ∫⁻ i, P.kept (i,j) ∂μ

theorem full_meas : Measurable P.full :=
  P.measurable.exp.ennreal_ofReal.mul (P.right.borel.comp measurable_snd)

theorem kept_meas : Measurable P.kept := P.full_meas.mul P.test

theorem sub (z : I × J) : P.kept z ≤ P.full z := mul_le_of_le_one_right' (P.prob z)

theorem marginal (j : J) : ∫⁻ i, P.full (i,j) ∂μ = P.right.density j := by
  dsimp only [full]
  rw [lintegral_mul_const _ (P.given j).borel,(P.given j).mass,one_mul]

theorem second_le (j : J) : P.second j ≤ P.right.density j :=
  (lintegral_mono fun i => P.sub (i,j)).trans_eq (P.marginal j)

theorem first_meas [SFinite ν] : Measurable P.first := P.kept_meas.lintegral_prod_right'

theorem second_meas [SFinite μ] : Measurable P.second := P.kept_meas.lintegral_prod_left'

theorem first_eq [SFinite ν] : P.law.map Prod.fst = μ.withDensity P.first :=
  (TimeRing.forget_aux P.kept_meas (ae_of_all _ fun _ => rfl)).map_eq

theorem second_eq [SFinite μ] [SFinite ν] : P.law.map Prod.snd = ν.withDensity P.second := by
  ext S h
  rw [Measure.map_apply measurable_snd h,law,withDensity_apply _ (measurable_snd h),
    withDensity_apply _ h,← lintegral_indicator (measurable_snd h),← lintegral_indicator h,
    lintegral_prod_symm _ (P.kept_meas.indicator (measurable_snd h)).aemeasurable]
  apply lintegral_congr
  intro j
  by_cases e : j ∈ S
  · rw [indicator_of_mem e]
    exact lintegral_congr fun i => indicator_of_mem (show (i,j) ∈ Prod.snd ⁻¹' S from e) P.kept
  rw [indicator_of_notMem e]
  exact Eq.trans (lintegral_congr fun i =>
    indicator_of_notMem (show (i,j) ∉ Prod.snd ⁻¹' S from e) P.kept) lintegral_zero

end JointPins
end KSVacuum.Bands
