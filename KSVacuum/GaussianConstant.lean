import KSVacuum.FreeModes
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Integrate the six unconfined directions after one insertion

The translation is the actual blocked winding of the nonconstant field.
The integral is independent of that field for every plan, including
those with a first step of unequal spans.
-/

noncomputable section
open scoped Quaternion
open Finset MeasureTheory Real
namespace KSVacuum.Oscillator
open Hodge Axis
variable {N M : ℕ}

theorem winding_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (r : Plan N M)
    {A : Cochain E} (hp : Periodic N A) (i : Axis)
    (h : ∀ j, L (Linear.row N A i j) = 0) : L (Linear.B r A i) = 0 := by
  induction r generalizing A with
  | done => simpa [Linear.row, KSVacuum.transverse, Linear.B, Linear.reduce] using h 0
  | step s _ ih =>
    apply ih (Linear.block_periodic s hp)
    intro j
    rw [Linear.row_block s hp,avg,map_smul,map_sum]
    simp [h]

variable (hn : 0 < N) (r : Plan N M)

theorem wind_imaginary (u : Space N) (i : Axis) : (wind hn r i u).re = 0 := by
  let L : ℍ →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ _ _ _
  apply winding_linear L r (field_periodic hn u) i
  intro j
  rw [Linear.row,Linear.segment_sum,map_sum]
  exact sum_eq_zero fun k _ => field_angular hn u _ _

def shiftColor (u : Space N) : Six :=
  WithLp.toLp 2 fun j =>
    let q := wind hn r j.1 u
    ![q.imI,q.imJ,q.imK] j.2

theorem color_shift (u : Space N) (i : Axis) :
    color i (shiftColor hn r u) = wind hn r i u := by
  ext <;> simp [color,shiftColor,wind_imaginary]

theorem translated_pin (u : Space N) (z : Six) :
    pinMass r (field hn (embed hn z + u)) = ‖z + shiftColor hn r u‖^2 := by
  rw [const_pin,← color_norm,map_add,map_add,color_shift,color_shift]

theorem gaussian_six {b : ℝ} (hb : 0 < b) (a : Six) :
    (∫ z : Six, exp (-b*‖z+a‖^2)) = (π/b)^3 := by
  have e := integral_add_right_eq_self (μ := volume) (fun z : Six => exp (-b*‖z‖^2)) a
  rw [e, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, six_rank,
    show (↑(6:ℕ)/2 : ℝ) = ↑(3:ℕ) by norm_num, rpow_natCast]

theorem single_insertion (u : Space N) {t α : ℝ} (ht : 0 < t) (ha : 0 < α) :
    (2*π*t)⁻¹^3 * (∫ z : Six, exp (-(t*α/2)*pinMass r (field hn (embed hn z + u)))) =
      1/(t^6*α^3) := by
  simp_rw [translated_pin]
  rw [gaussian_six (by positivity)]
  have hp := pi_pos
  field_simp

end KSVacuum.Oscillator
