import Mathlib.Probability.Moments.Tilted
import KSVacuum.ScaleLoss

/-!
# Concentration from the variance of every linear tilt

All measures are genuine probability measures. The random variable
is the coordinate centered at its own mean on the current rectangle.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
namespace KSVacuum.Cube

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℝ} {s v : ℝ}

structure TiltBound (X : Ω → ℝ) (μ : Measure Ω) (s : ℝ) : Prop where
  center : ∫ ω, X ω ∂μ = 0
  integrable : ∀ t : ℝ, Integrable (fun ω => exp (t * X ω)) μ
  bound : ∀ t : ℝ, variance X (μ.tilted (fun ω => t * X ω)) ≤ s

theorem exp_integrable [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    {b : ℝ} (h : ∀ᵐ ω ∂μ, |X ω| ≤ b) (t : ℝ) :
    Integrable (fun ω => exp (t * X ω)) μ := by
  apply (integrable_const (exp (|t| * b))).mono'
  · exact (hX.const_mul t).exp.aestronglyMeasurable
  filter_upwards [h] with ω hω
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hω (abs_nonneg _)))

namespace TiltBound

theorem neg (h : TiltBound X μ s) : TiltBound (-X) μ s := by
  have hn (t : ℝ) : (fun ω => t * (-X) ω) = fun ω => -t * X ω := by
    ext
    simp
  constructor
  · simp [integral_neg, h.center]
  · intro t
    simpa using h.integrable (-t)
  · intro t
    rw [variance_neg, hn]
    exact h.bound _

variable [IsProbabilityMeasure μ]

theorem cgf_le (h : TiltBound X μ s) {t : ℝ} (ht : 0 < t) :
    cgf X μ t ≤ s * t^2/2 := by
  have k : integrableExpSet X μ = univ := eq_univ_of_forall h.integrable
  obtain ⟨u,_,hu⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht h.center (by simp [k])
  rw [hu, ← variance_tilted_mul (by simp [k])]
  gcongr
  exact h.bound u

theorem upper (h : TiltBound X μ s) (hs : 0 < s) (hv : 0 < v) :
    μ.real {ω | v ≤ X ω} ≤ exp (-(v^2)/(2*s)) := by
  have ht := div_pos hv hs
  apply (measure_ge_le_exp_cgf v ht.le (h.integrable (v/s))).trans
  apply exp_le_exp.mpr
  apply (add_le_add le_rfl (h.cgf_le ht)).trans
  exact le_of_eq (by field_simp; ring)

theorem tails (h : TiltBound X μ s) (hs : 0 < s) (hv : 0 < v) :
    μ.real {ω | v ≤ |X ω|} ≤ 2 * exp (-(v^2)/(2*s)) := by
  have e : {ω | v ≤ |X ω|} = {ω | v ≤ X ω} ∪ {ω | v ≤ (-X) ω} := by
    ext
    simp only [mem_ofPred_eq, mem_union, le_abs, Pi.neg_apply]
  rw [e, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (h.upper hs hv) (h.neg.upper hs hv))

end TiltBound

def η : ℝ := 49/100

def width (a r : ℝ) := a * r ^ η

theorem scale_exponent {a c r : ℝ} (hr : 0 < r) (hc : 0 < c) :
    -((width a r / 2)^2)/(2*(r/c)) = -(c*a^2/8) * r ^ (-Scales.q) := by
  have e : (r ^ η)^2/r = r^(-Scales.q) := by
    rw [← rpow_mul_natCast hr.le, show η * ((↑(2:ℕ)):ℝ) = 1 + -Scales.q by
      norm_num [η,Scales.q], rpow_add hr, rpow_one]
    field_simp
  rw [← e, width]
  field_simp
  ring

theorem coordinate_tail [IsProbabilityMeasure μ] {a c r m m' : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 0 < c)
    (h : TiltBound (fun ω => X ω - m) μ (r/c)) (hm : |m-m'| ≤ width a r/4) :
    μ.real {ω | width a r < |X ω - m'|} ≤ 2 * Scales.tail (c*a^2/8) r := by
  have hw : 0 < width a r := mul_pos ha (rpow_pos_of_pos hr _)
  have e := h.tails (div_pos hr hc) (half_pos hw)
  rw [scale_exponent hr hc] at e
  refine le_trans (measureReal_mono ?_) e
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  linarith [abs_sub_le (X ω) m m']

end KSVacuum.Cube
