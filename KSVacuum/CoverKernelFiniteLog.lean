import KSVacuum.CoverKernelIntertwine
import KSVacuum.HessianLog

/-!
# Exact transfer of the logarithm and exponential error between finite periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Matrix
open scoped MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J]
variable {p : J → I} {A B : Mat I} {H K : Mat J} {G : Grid J}
    {α C c V L : ℝ} {k : ℕ}


/-- A repeated label has no other representative within the specified distance. -/
def Apart (p : J → I) (G : Grid J) (L : ℝ) :=
  ∀ x y, p y = p x → y ≠ x → L ≤ G.d x y

namespace Intertwines

theorem sub (h : Intertwines p A H) (b : Intertwines p B K) :
    Intertwines p (A-B) (H-K) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (b.smul (-1))

variable [DecidableEq I]

theorem entry (h : Intertwines p A H) (x : J) (y : I) :
    A (p x) y = ∑ j, if p j = y then H x j else 0 := by
  have t := congrFun (h (fun i => if i = y then 1 else 0)) x
  simpa [Matrix.mulVec,dotProduct] using t.symm

variable [DecidableEq J]

theorem logarithm (h : Intertwines p A H) (a : A.PosDef) (b : H.PosDef) :
    Intertwines p (cfc log A) (cfc log H) := by
  rw [log_product a,log_product b]
  exact (h.sub identity).mul (h.average a b segment)

theorem error (h : Intertwines p A H) (s : Apart p G L) (a : 0 ≤ α)
    (b : G.Rows α C H) (x y : J) :
    |A (p x) (p y) - H x y| ≤ exp (-α*(L-G.d x y))*C := by
  have r : H x y = ∑ j : J, if j = y then H x j else 0 := by simp
  rw [h.entry x,r,← sum_sub_distrib]
  have m := mul_le_mul_of_nonneg_left (b x) (exp_pos (-α*(L-G.d x y))).le
  rw [mul_sum] at m
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans m)
  intro j _
  by_cases e : j = y
  · subst j
    simp
    positivity
  by_cases f : p j = p y
  · have d : L - G.d x y ≤ G.d x j := by
      have t := (s y j f e).trans (G.tri y x j)
      rw [G.flip y x] at t
      linarith only [t]
    rw [ite_eq_left f,ite_eq_right e,sub_zero,← mul_assoc,← exp_add]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (one_le_exp (by linarith only [mul_le_mul_of_nonneg_left d a]))
  simp [e,f]
  positivity

theorem log_error (h : Intertwines p A H) (s : Apart p G L)
    (a : A.PosDef) (b : H.PosDef) (q : Localized G α c C H)
    (g : G.Growth V k) (v : 0 ≤ V) (x : J) :
    |cfc log A (p x) (p x) - cfc log H x x| ≤
      exp (-(decay α c C/2)*L)*((C+1)*bill V α c C k) := by
  simpa only [G.zero,sub_zero] using (h.logarithm a b).error s (half_pos q.range.1).le
    (q.log_bound b.isHermitian g v).1 x x

end Intertwines

end KSVacuum.Hessian.Cover
