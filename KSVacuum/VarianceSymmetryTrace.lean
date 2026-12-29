import KSVacuum.VarianceSymmetryTriples
import KSVacuum.VarianceSymmetryMatrix

/-!
# Partial traces on each colour triple are invariant under independent frame rotations
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Matrix Hessian Hessian.Coordinates Radial
variable {I : Type} [Fintype I] (A : I → Triple →L[ℝ] Triple) (i : I)

omit [Fintype I] in
theorem block_axis (j : I) (c d : Fin 3) :
    frameMatrix (blocks A) (j,d) (i,c) =
      if j = i then A i (axis c) d else 0 := by
  change A j (sector j (axis (i,c))) d = _
  by_cases h : j = i
  · subst j
    have e : sector i (axis (i,c)) = axis c := by
      funext a
      simp [sector_apply,axis_at]
    rw [e,ite_eq_left rfl]
  have e : sector j (axis (i,c)) = 0 := by
    funext a
    simp [sector_apply,axis_at,h]
  rw [e,map_zero,ite_eq_right h]
  rfl

theorem block_column (c : Fin 3) (f : I × Fin 3 → ℝ) :
    ∑ j, frameMatrix (blocks A) j (i,c) * f j =
      ∑ d, A i (axis c) d * f (i,d) := by
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp only [block_axis,↓reduceIte]
  · intro j _ e
    simp only [block_axis,ite_eq_right e,zero_mul,sum_const_zero]
  simp

theorem block_diagonal (a : ∀ j, Orthogonal (A j)) (X : Mat (I × Fin 3)) :
    ∑ c, ((frameMatrix (blocks A))ᴴ * X * frameMatrix (blocks A)) (i,c) (i,c) =
      ∑ c, X (i,c) (i,c) := by
  rw [mul_assoc]
  refine Eq.trans ?_ ((a i).diagonal (fun j k => X (i,j) (i,k)))
  refine sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]
  rw [block_column A i c (fun j => (X * frameMatrix (blocks A)) j (i,c))]
  refine sum_congr rfl fun d _ => congrArg (fun z => A i (axis c) d * z) ?_
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (X (i,d) _)]
  exact block_column A i c (fun j => X (i,d) j)

end KSVacuum.Perturbed.Variance
