import KSVacuum.NeumannAnchor

/-!
# From a distant perturbation to a small weighted gradient norm
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open Hessian
variable {G : Hessian.Grid I} {α s C D V : ℝ} {k : ℕ} {i : I} {u : I → ℝ}

/-- Envelope for the gradient difference at a common configuration. -/
def Remote (G : Hessian.Grid I) (α C D : ℝ) (i : I) (u : I → ℝ) :=
  ∀ j, |u j| ≤ C * exp (-α * max (D - G.d i j) 0)

def attenuation (s D : ℝ) := exp (-(s/2) * D)
def budget (V s : ℝ) (k : ℕ) := √(price V (2*s) k)

theorem atten_pos (s D : ℝ) : 0 < attenuation s D := exp_pos _
theorem budget_nonneg (V s : ℝ) (k : ℕ) : 0 ≤ budget V s k := sqrt_nonneg _

namespace Remote

variable (h : Remote G α C D i u) (hc : 0 ≤ C) (hs : 0 < s) (hl : s/2 ≤ α)
include h hs hl

include hc in

theorem at_anchor : |u i| ≤ C * attenuation s D := by
  apply (h i).trans
  apply mul_le_mul_of_nonneg_left _ hc
  rw [attenuation, exp_le_exp, Hessian.Grid.zero, sub_zero, neg_mul, neg_mul, neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (half_pos hs).le).trans
    (mul_le_mul_of_nonneg_right hl (le_max_right _ _))

theorem entry (j : I) :
    exp (-(s*G.d i j))^2 * u j^2 ≤
      (C * attenuation s D)^2 * exp (-s * G.d i j) := by
  let z := max (D - G.d i j) 0
  have r : s/2 * (D-G.d i j) ≤ α * z :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (half_pos hs).le).trans
      (mul_le_mul_of_nonneg_right hl (le_max_right _ _))
  apply le_trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    ((h j).trans (le_abs_self _))) (sq_nonneg _))
  rw [mul_pow, mul_left_comm, attenuation, mul_pow C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [pow_two, ← exp_add, exp_le_exp]
  unfold z at r
  linarith

variable [Fintype I]

theorem norm (growth : G.Growth V k) (hv : 0 ≤ V) :
    (∑ j, exp (-(s*G.d i j))^2 * u j^2) ≤ (C * budget V s k * attenuation s D)^2 := by
  apply (sum_le_sum (s := Finset.univ) fun j _ => h.entry hs hl j).trans
  rw [← mul_sum]
  have v := growth.shell hv (by positivity : 0 < 2*s) i
  rw [show (2*s)/2 = s by ring] at v
  apply (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans_eq
  rw [mul_pow, mul_pow, budget, mul_pow,
    Real.sq_sqrt (price_nonneg hv (by positivity) k)]
  ring

theorem restricted (p : I → Prop) [DecidablePred p] (growth : G.Growth V k) (hv : 0 ≤ V) :
    (∑ j : Free p, exp (-(s*G.d i j.val))^2 * u j.val^2) ≤
      (C * budget V s k * attenuation s D)^2 :=
  (subset_sum (fun j => ¬p j) (fun j => exp (-(s*G.d i j))^2 * u j^2)
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (h.norm hs hl growth hv)

end Remote

end KSVacuum.Neumann
