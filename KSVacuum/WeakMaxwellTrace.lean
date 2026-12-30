import KSVacuum.WeakMaxwellRepresentation

/-!
# Quaternion lengths and pin costs in terms of the ordinary matrix trace
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate

/-- The norm on quaternion coefficients equals the Frobenius norm divided by √2. -/
def magnitude (A : Mat) := Real.sqrt ((star A * A).trace.re / 2)

/-- Twice the squared quaternion distance, including for smoothed nonunit products. -/
def loopLoss (A : Mat) := (star (A-1) * (A-1)).trace.re

theorem trace_product (q : ℍ) :
    (star (encode q) * encode q).trace.re = 2*‖q‖^2 := by
  rw [← encode_star,← encode_mul,Quaternion.star_mul_self,encode_trace,
    Complex.ofReal_re,fundTrace,Quaternion.re_coe,Quaternion.normSq_eq_norm_mul_self,sq]

theorem magnitude_encode (q : ℍ) : magnitude (encode q) = ‖q‖ := by
  rw [magnitude,trace_product,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_sq (norm_nonneg _)]

theorem loss_encode (q : ℍ) : loopLoss (encode q) = 2*‖q-1‖^2 := by
  unfold loopLoss
  rw [show encode q - 1 = encode (q-1) by rw [map_sub,encode_one],trace_product]

theorem trace_loss (q : ℍ) :
    loopLoss (encode q) = 2*(1 + ‖q‖^2 - (encode q).trace.re) := by
  rw [loss_encode,encode_trace,Complex.ofReal_re,fundTrace,
    Quadrature.Hopf.norm_components,Quadrature.Hopf.norm_components]
  simp
  ring

theorem unit_loss (q : GroupQ) :
    loopLoss (mat q) = 2*(2-(mat q).trace.re) := by
  rw [← encode_unit,trace_loss,repr_unit,one_pow,one_add_one_eq_two]

end KSVacuum.Physical.FixedBox.Fundamental
