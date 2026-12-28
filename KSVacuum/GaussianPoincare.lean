import KSVacuum.QuarterArc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A dimension-free Gaussian Poincaré inequality

The quarter-circle argument gives π²/8. This constant suffices for
a uniform first gap even before restriction to invariant functions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Gaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {f : E → ℂ}

theorem arc_energy (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ u, ∫ t, directional f (spin t u) ∂arc ∂pair E) =
      π/2 * ∫ x, gradientSq b f x ∂stdGaussian E := by
  rw [← integral_prod _ (arc_int h k),integral_prod_symm _ (arc_int h k),
    ← directional_eq b h k,← arc_mass,← smul_eq_mul,← integral_const]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    simp only []
    rw [← integral_map (spin_law t).measurable.aemeasurable
      (f := directional f) (directional_cont h).aestronglyMeasurable,(spin_law t).map_eq]

theorem poincare (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ x, ‖f x‖^2 ∂stdGaussian E) - ‖∫ x, f x ∂stdGaussian E‖^2 ≤
      π^2/8 * ∫ x, gradientSq b f x ∂stdGaussian E := by
  have l : MemLp f 2 (stdGaussian E) := h.continuous.memLp_of_hasCompactSupport k
  have t := integral_mono (secant_int l)
    ((arc_int h k).integral_prod_left.const_mul (π/2)) (arc_bound h)
  rw [secant l,integral_const_mul,arc_energy b h k] at t
  linarith

theorem poincare_bound (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    4/5 * ((∫ x, ‖f x‖^2 ∂stdGaussian E) - ‖∫ x, f x ∂stdGaussian E‖^2) ≤ ∫ x, gradientSq b f x ∂stdGaussian E := by
  have t := poincare b h k
  have v : π^2/8 ≤ 5/4 := by nlinarith [pi_pos,pi_lt_d2]
  have a : 0 ≤ ∫ x, gradientSq b f x ∂stdGaussian E :=
    integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith [t.trans (mul_le_mul_of_nonneg_right v a)]

end KSVacuum.Gaussian
