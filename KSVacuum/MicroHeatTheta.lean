import KSVacuum.MicroHeatSpectral
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The differentiated Jacobi theta series is the sine-weighted heat kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

theorem int_pair {f : ℤ → ℝ} {v : ℝ} (h : HasSum f v) :
    v = f 0 + ∑' n : ℕ, (f (n+1) + f (-(n+1))) := by
  have t := h.nat_add_neg
  have d := t.tsum_eq.symm.trans t.summable.tsum_eq_zero_add
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,neg_zero] at d
  linarith

def imaginaryTime (a : ℝ) := (a:ℂ) * Complex.I

theorem imaginaryTime_im (a : ℝ) : (imaginaryTime a).im = a := by simp [imaginaryTime]

theorem theta_wave (a x : ℝ) (n : ℤ) :
    (jacobiTheta₂'_term n (-(x:ℂ)) (imaginaryTime a)).re =
      2*π*n * sin (2*π*n*x) * exp (-π*a*(n:ℝ)^2) := by
  rw [jacobiTheta₂'_term,jacobiTheta₂_term,imaginaryTime]
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
    Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.exp_re,Complex.exp_im,sq,mul_zero,zero_mul,mul_one,zero_add,add_zero,
    neg_zero,sub_zero,zero_sub]
  simp only [mul_neg,neg_mul,sin_neg]
  ring_nf

theorem theta_sine {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (jacobiTheta₂' (-(x:ℂ)) (imaginaryTime a)).re =
      4*π * ∑' n : ℕ, (((n:ℝ)+1) * sin (2*π*(n+1:ℝ)*x) * exp (-π*a*(n+1:ℝ)^2)) := by
  have e : 0 < (imaginaryTime a).im := (imaginaryTime_im a).symm ▸ ha
  have y := Complex.hasSum_re (hasSum_jacobiTheta₂'_term (-(x:ℂ)) e)
  rw [int_pair y,theta_wave,Int.cast_zero,mul_zero,zero_mul,zero_mul,zero_add,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [theta_wave,theta_wave]
  push_cast
  simp only [mul_neg,neg_mul,sin_neg,neg_sq]
  ring

end KSVacuum.Physical.PW.Micro
