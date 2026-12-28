import KSVacuum.HessianMetric

/-!
# Submultiplicative weighted row and column bounds
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}

namespace Grid

theorem Rows.mul (h : G.Rows α M H) (l : G.Rows α L K) (ha : 0 ≤ α) (hl : 0 ≤ L) :
    G.Rows α (M*L) (H*K) := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) hl)
  rw [sum_mul]
  let F := fun i j => exp (α*G.d i j) * |H i j|
  let E := fun i j => exp (α*G.d i j) * |K i j|
  apply le_trans (b:=∑ j, ∑ k, F i k * E k j)
  · refine sum_le_sum fun j _ => ?_
    rw [Matrix.mul_apply]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (exp_pos _).le).trans
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    unfold F E
    rw [abs_mul,mul_mul_mul_comm,← exp_add,← mul_add]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (G.tri i k j) ha)) (by positivity)
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (l k) (by positivity)

theorem Bound.mul (h : G.Bound α M H) (l : G.Bound α L K)
    (ha : 0 ≤ α) (hm : 0 ≤ M) (hl : 0 ≤ L) :
    G.Bound α (M*L) (H*K) := by
  refine ⟨h.1.mul l.1 ha hl,?_⟩
  rw [transpose_mul,mul_comm M L]
  exact l.2.mul h.2 ha hm

theorem Rows.sub (h : G.Rows α M H) (l : G.Rows α L K) :
    G.Rows α (M+L) (H-K) := by
  intro i
  apply le_trans _ (add_le_add (h i) (l i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add,Matrix.sub_apply]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (exp_pos _).le

theorem Bound.sub (h : G.Bound α M H) (l : G.Bound α L K) :
    G.Bound α (M+L) (H-K) := by
  exact ⟨h.1.sub l.1,by rw [transpose_sub]; exact h.2.sub l.2⟩

theorem identity [DecidableEq I] (G : Grid I) (α : ℝ) : G.Bound α 1 (1 : Mat I) := by
  rw [Bound,transpose_one,and_self]
  intro i
  simp [Matrix.one_apply,abs_ite,mul_ite,Grid.zero]

end Grid
end KSVacuum.Hessian
