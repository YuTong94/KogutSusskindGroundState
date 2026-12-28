import KSVacuum.HessianLog

/-!
# Linear combinations under the same weight
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}

namespace Grid

omit [DecidableEq I] in
theorem Rows.add (h : G.Rows α M H) (l : G.Rows α L K) :
    G.Rows α (M+L) (H+K) := by
  intro i
  apply le_trans _ (add_le_add (h i) (l i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add,Matrix.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le

omit [DecidableEq I] in
theorem Bound.add (h : G.Bound α M H) (l : G.Bound α L K) :
    G.Bound α (M+L) (H+K) :=
  ⟨h.1.add l.1,by rw [transpose_add]; exact h.2.add l.2⟩

omit [DecidableEq I] in
theorem Rows.smul (h : G.Rows α M H) (ha : 0 ≤ a) :
    G.Rows α (a*M) (a • H) := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left (h i) ha)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,mul_left_comm]

omit [DecidableEq I] in
theorem Bound.smul (h : G.Bound α M H) (ha : 0 ≤ a) :
    G.Bound α (a*M) (a • H) :=
  ⟨h.1.smul ha,by rw [transpose_smul]; exact h.2.smul ha⟩

end Grid

theorem add_eval (s : H.IsHermitian) (f g : ℝ → ℝ) :
    s.cfc f + s.cfc g = s.cfc (fun x => f x + g x) := by
  rw [diagonal_eval,diagonal_eval,diagonal_eval,← map_add,diagonal_add]

theorem scale_eval (s : H.IsHermitian) (a : ℝ) (f : ℝ → ℝ) :
    a • s.cfc f = s.cfc (fun x => a * f x) := by
  rw [diagonal_eval,diagonal_eval,← map_smul,← diagonal_smul]
  rfl

end KSVacuum.Hessian
