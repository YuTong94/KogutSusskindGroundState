import KSVacuum.RegularUpperHolderCurve

/-!
# Diagonal powers with a constant zero on the nullspace
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

def magnitude (x : ℝ) (z : ℂ) :=
  if x = 0 then (0 : ℂ) else Complex.exp ((log x : ℂ) * z)

theorem magnitude_diff (x : ℝ) : Differentiable ℂ (magnitude x) := by
  unfold magnitude
  by_cases e : x = 0
  · simp only [ite_eq_left e]
    exact differentiable_const _
  · simp only [ite_eq_right e]
    exact ((differentiable_const _).mul differentiable_id).cexp

theorem magnitude_real {x t : ℝ} (p : 0 ≤ x) (h : 0 < t) :
    magnitude x t = ((x^t : ℝ) : ℂ) := by
  rcases p.eq_or_lt with e|e
  · rw [← e,magnitude,ite_eq_left rfl,zero_rpow h.ne',Complex.ofReal_zero]
  · rw [magnitude,ite_eq_right e.ne',rpow_def_of_pos e,Complex.ofReal_exp,Complex.ofReal_mul]

theorem magnitude_le {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) (z : ℂ) (e : 0 ≤ z.re) :
    ‖magnitude x z‖ ≤ 1 := by
  rw [magnitude]
  split
  · simp
  rw [Complex.norm_exp,exp_le_one_iff,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (log_nonpos p q) e

theorem magnitude_one {x : ℝ} (p : 0 ≤ x) (z : ℂ) (e : z.re = 1) :
    ‖magnitude x z‖ = x := by
  rcases p.eq_or_lt with a|a
  · simp [← a,magnitude]
  rw [magnitude,ite_eq_right a.ne',Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,e,mul_one,exp_log a]

def diagCurve (x : I → ℝ) (p : ∀ i, 0 ≤ x i) (q : ∑ i, x i ≤ 1) : Curve I where
  val z := diagonal fun i => magnitude (x i) z
  analytic := by
    intro i j
    by_cases e : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact magnitude_diff _
    simp only [diagonal_apply_ne _ e]
    exact differentiable_const _
  contract z e := mat_diag fun i => magnitude_le (p i)
    ((single_le_sum (fun j _ => p j) (mem_univ i)).trans q) z e
  boundary z e A a := by
    simp only [Matrix.trace,diag_apply,mul_diagonal]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans q)
    intro i _
    rw [norm_mul,magnitude_one (p i) z e]
    exact mul_le_of_le_one_left (p i) ((norm_apply_le_l2_opNorm A i i).trans a)

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
