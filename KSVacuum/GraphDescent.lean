import KSVacuum.ScaledInverse

/-!
# A two-step polynomial contraction, uniform in the angle and the grid
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

theorem bracket_sub (v w u : System N m) :
    bracket v (w-u) = bracket v w - bracket v u := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ u,bracket_add,bracket_smul,neg_one_mul,sub_eq_add_neg]

theorem bracket_sub_left (v w u : System N m) :
    bracket (w-u) v = bracket w v - bracket u v := by
  rw [← bracket_symm,bracket_sub,map_sub,bracket_symm,bracket_symm]

theorem bracket_scale_left (v w : System N m) (x : ℝ) :
    bracket ((x:ℂ) • w) v = x * bracket w v := by
  rw [← bracket_symm,bracket_smul,map_mul,Complex.conj_ofReal,bracket_symm]

theorem graph_step (v : System N m) (x : ℝ) :
    let T := pre g f D c t N m
    graph k c (v - (x:ℂ) • T (T v))^2 =
      graph k c v^2 - 2*x*graph k c (T v)^2 + x^2*graph k c (T (T v))^2 := by
  intro T
  have a₀ : bracket v (gram k c N m (T (T v))) = (graph k c (T v):ℂ)^2 := by
    unfold T
    rw [pre_symm,gram_self]
  have b₀ : bracket (T (T v)) (gram k c N m v) = (graph k c (T v):ℂ)^2 := by
    rw [← bracket_symm,← gram_symm,a₀,map_pow,Complex.conj_ofReal]
  apply Complex.ofReal_injective
  push_cast
  rw [← gram_self,bracket_sub_left,bracket_scale_left,map_sub,map_smul,bracket_sub,
    bracket_sub,bracket_smul,bracket_smul,gram_self,gram_self,a₀,b₀]
  ring

theorem contraction_arithmetic (x y z B : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (e : z ≤ upperConstant B * y) (l : x ≤ lowerConstant B * y) :
    x^2-2*stepSize B*y^2+stepSize B^2*z^2 ≤ (rate B*x)^2 := by
  have q := (step_size B).1
  have r : 0 < upperConstant B := by linarith [upper_ge B]
  have j : 0 < lowerConstant B := by linarith [lower_ge B]
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz e 2) (sq_nonneg (stepSize B))
  rw [show stepSize B^2*(upperConstant B*y)^2 = stepSize B*y^2 by
    unfold stepSize; field_simp] at u
  have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx l 2)
    (show 0 ≤ stepSize B / lowerConstant B^2 by positivity)
  rw [show stepSize B / lowerConstant B^2 * (lowerConstant B*y)^2 = stepSize B*y^2 by
    field_simp] at s
  rw [mul_pow,rate_sq]
  linarith only [u,s]

include h p' a in
theorem contraction (v : System N m) :
    let T := pre g f D c t N m
    graph k c (v - (stepSize B:ℂ) • T (T v)) ≤ rate B * graph k c v := by
  intro T
  apply le_of_sq_le_sq _ (mul_nonneg (rate_range B).1 (graph_nonneg _))
  unfold T
  rw [graph_step]
  exact contraction_arithmetic _ _ _ _ (graph_nonneg _) (graph_nonneg _)
    (pre_upper h p' a _) (pre_lower h p' a v)

end KSVacuum.Uneven.Slab
