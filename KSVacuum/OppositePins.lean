import KSVacuum.JointPins

/-!
# Integrating out the opposite pins of an independent source

One may choose a different second pin in each source term. The
normalization of the second marginal then removes that variable.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

namespace JointPins
variable (P : JointPins μ ν)

variable (S : JointPins μ ν)

theorem conditional (i : I) (j : J)
    (h : ∀ z : J, (P.given j).Near (S.given z) D) :
    discount D * S.first i ≤ (P.given j).density i := by
  have m : Measurable (fun z => S.kept (i,z)) :=
    S.kept_meas.comp (measurable_const.prodMk measurable_id)
  rw [first,← lintegral_const_mul _ m]
  have b : (∫⁻ z, (P.given j).density i * S.right.density z ∂ν) =
      (P.given j).density i := by
    rw [lintegral_const_mul _ S.right.borel,S.right.mass,mul_one]
  refine le_trans (lintegral_mono fun z => ?_) b.le
  apply le_trans (mul_le_mul_right (S.sub (i,z)) (discount D))
  change discount D * ((S.given z).density i * S.right.density z) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_left ((P.given j).ratio (S.given z) (h z) i) _

theorem first_pin {i : I} (h : P.first i ≠ 0) : ∃ j : J, P.pass (i,j) ≠ 0 := by
  by_contra! e
  apply h
  simp [first,kept,e]

theorem second_pin {j : J} (h : P.second j ≠ 0) : ∃ i : I, P.pass (i,j) ≠ 0 := by
  by_contra! e
  apply h
  simp [second,kept,e]

instance law_finite [SFinite μ] [SFinite ν] : IsFiniteMeasure P.law where
  measure_univ_lt_top := by
    rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      lintegral_prod_symm _ P.kept_meas.aemeasurable]
    exact lt_of_le_of_lt (lintegral_mono P.second_le)
      (P.right.mass.trans_lt ENNReal.one_lt_top)

end JointPins
end KSVacuum.Bands
