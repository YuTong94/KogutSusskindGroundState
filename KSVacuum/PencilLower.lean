import KSVacuum.HessianWeights

/-!
# Uniform lower bounds on affine pencils after conjugation
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]

def pencil (H : Mat I) (a b : ℝ) : Mat I := a • H + b • (1 : Mat I)

theorem act_pencil (H : Mat I) (a b : ℝ) (x : I → ℝ) (i : I) :
    act (pencil H a b) x i = a * act H x i + b * x i := by
  simp [act,pencil,Matrix.one_apply,add_mul,mul_assoc,ite_mul,mul_ite,mul_sum,sum_add_distrib]

theorem pencil_lower {H : Mat I} (h : Lower H c) (ha : 0 ≤ a) (b : ℝ) :
    Lower (pencil H a b) (a*c+b) := by
  intro x
  have e (i : I) : x i * act (pencil H a b) x i =
      a*(x i * act H x i) + b * x i ^ 2 := by rw [act_pencil]; ring
  simp only [e,sum_add_distrib,← mul_sum,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h x) ha) le_rfl

omit [Fintype I] in
theorem pencil_conjugate (H : Mat I) (a b : ℝ) (w : I → ℝ) :
    conjugate (pencil H a b) w = pencil (Matrix.of (conjugate H w)) a b := by
  funext i j
  by_cases e : i = j
  · simp [conjugate,pencil,e]
  simp [conjugate,pencil,e,mul_left_comm]

theorem Localized.pencil_weighted (h : Localized G α c M H) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : I) :
    Lower (conjugate (pencil H a b) (fun j => -decay α c M*G.d i j)) ((a*c+b)/2) := by
  rw [pencil_conjugate]
  intro x
  apply le_trans _ (pencil_lower (H:=Matrix.of _) (h.weighted i) ha b x)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end KSVacuum.Hessian
