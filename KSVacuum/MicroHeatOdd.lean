import KSVacuum.MicroHeatSpectral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-sided control of the slope of an odd Gaussian away from the origin
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def oddGaussian (t x : ℝ) := x * exp (-2*x^2/t)

def imageTerm (t θ : ℝ) (n : ℤ) := oddGaussian t (θ + 2*π*n)

def fall (t x : ℝ) := (4*(x^2/t)-1) * exp (-2*x^2/t)

theorem odd_neg (t x : ℝ) : oddGaussian t (-x) = -oddGaussian t x := by
  simp [oddGaussian]

theorem odd_derivative (t x : ℝ) : HasDerivAt (oddGaussian t) (-fall t x) x := by
  have h := (hasDerivAt_id' x).mul ((((hasDerivAt_pow 2 x).const_mul (-2)).div_const t).exp)
  convert h using 1
  · rfl
  unfold fall
  ring

theorem odd_value {x y : ℝ} (t : ℝ) (h : x < y) :
    ∃ z ∈ Set.Ioo x y, oddGaussian t x - oddGaussian t y = (y-x)*fall t z := by
  have d : Continuous (oddGaussian t) := by unfold oddGaussian; fun_prop
  obtain ⟨z,e,m⟩ := exists_hasDerivAt_eq_slope (oddGaussian t) (fun z => -fall t z) h
    d.continuousOn (fun z _ => odd_derivative t z)
  refine ⟨z,e,?_⟩
  have q := (eq_div_iff (sub_pos.mpr h).ne').mp m
  linarith

variable {t x y : ℝ} (ht : 0 < t) (hu : t ≤ 1)

include ht hu in
theorem fall_lower (hx : 1 ≤ x) : exp (-2*x^2/t) ≤ fall t x := by
  have e : 1 ≤ x^2/t := (le_div_iff₀ ht).mpr (by nlinarith)
  exact le_mul_of_one_le_left (exp_pos _).le (by linarith)

theorem fall_upper (x : ℝ) : fall t x ≤ 4 * exp (-x^2/t) := by
  rw [fall,show -x^2/t = x^2/t + -2*x^2/t by ring,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [add_one_le_exp (x^2/t)]

include ht hu in
theorem odd_gap (hx : 1 ≤ x) (h : x < y) :
    (y-x)*exp (-2*y^2/t) ≤ oddGaussian t x - oddGaussian t y ∧
    oddGaussian t x - oddGaussian t y ≤ (y-x)*(4*exp (-x^2/t)) := by
  obtain ⟨z,⟨u,v⟩,e⟩ := odd_value t h
  rw [e]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h.le)
    apply le_trans _ (fall_lower ht hu (hx.trans u.le))
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) ht.le)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h.le)
  apply (fall_upper (t := t) z).trans
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) ht.le)) (by norm_num)

end KSVacuum.Physical.PW.Micro
