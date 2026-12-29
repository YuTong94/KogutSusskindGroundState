import KSVacuum.HaarLinkChart
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# The exponential in half-angle coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

variable (x y : Color) (i : Fin 3)

def half (x : Color) := ‖embed x‖
def c (x : Color) := Real.cos (half x)
def s (x : Color) := Real.sin (half x) / half x

theorem embed_re : (embed x).re = 0 := by
  have h := congrArg (fun z : Q => z.re) (embed_skew x)
  simp only [Quaternion.re_star,Quaternion.re_neg] at h
  linarith

theorem half_positive (h : x ≠ 0) : 0 < half x := by
  apply norm_pos_iff.mpr
  intro e
  apply h
  funext i
  rw [← embed_coord x i,e]
  simp [tangentCoord]

theorem half_square :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 4 * half x ^ 2 := by
  rw [half,← real_inner_self_eq_norm_sq,Quaternion.inner_def]
  simp [embed_apply,Fin.sum_univ_three,gen,axisQ]
  ring

theorem rotate_explicit : (rotate x : Q) = c x • (1 : Q) + s x • embed x := by
  rw [rotate_val,Quaternion.exp_of_re_eq_zero _ (embed_re x)]
  simp [c,s,half,Algebra.smul_def]

theorem scaled_identity (h : x ≠ 0) : c x ^ 2 + s x ^ 2 * half x ^ 2 = 1 := by
  have t := (half_positive x h).ne'
  rw [s,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ t),add_comm]
  exact Real.sin_sq_add_cos_sq _

end KSVacuum.Atlas.ExponentialDensity
