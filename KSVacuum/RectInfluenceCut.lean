import KSVacuum.RectBranchExterior
import KSVacuum.HessianChartMask

/-!
# Cutting parent increments outside a ball
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Hessian Hessian.Coordinates Finset
variable {k n m l r N M T : ℕ}
  (v : Vert n m l) (S : ℕ) (V : Edge n m l → GroupQ)
  (X : Edge n m l → Color)

abbrev Label (n m l : ℕ) := Edge n m l × Fin 3

def keep : (Edge n m l → Color) →L[ℝ] (Edge n m l → Color) :=
  ContinuousLinearMap.pi fun i =>
    if Near S v i.1 then ContinuousLinearMap.proj i else 0

theorem keep_apply (i : Edge n m l) : keep v S X i = if Near S v i.1 then X i else 0 := by
  simp only [keep,ContinuousLinearMap.pi_apply]
  split <;> rfl

variable [NeZero n] [NeZero m] [NeZero l]

theorem keep_norm : ‖keep v S‖ ≤ 1 := by
  refine (keep v S).opNorm_le_bound zero_le_one fun y => ?_
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [keep_apply]
  split
  · exact norm_le_pi_norm _ _
  · simp

omit [NeZero n] [NeZero m] [NeZero l] in
theorem keep_agree : Agree v S (shiftedParent V X) (shiftedParent V (keep v S X)) := by
  intro i h
  rw [shiftedParent,shiftedParent,keep_apply,ite_eq_left h]

def impulse (i : Label n m l) (e : Edge n m l) : Color := if e = i.1 then axis i.2 else 0

theorem impulse_norm (i : Label n m l) : ‖impulse i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro e
  rw [impulse]
  split
  · exact axis_norm _
  · simp

omit [NeZero n] [NeZero m] [NeZero l] in
theorem keep_zero (i : Label n m l) (d : ¬ Near S v i.1.1) :
    keep v S (impulse i) = 0 := by
  funext e
  rw [keep_apply,impulse]
  by_cases t : e = i.1
  · rw [t,ite_eq_right d]; rfl
  · simp [t]

end KSVacuum.Haar.Forest.Rect.Mesh
