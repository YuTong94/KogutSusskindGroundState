import KSVacuum.VarianceSymmetryLog
import KSVacuum.HessianChartEquivariant

/-!
# Reindexing the stationary point and individual diagonal logarithms
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Matrix Hessian Hessian.Coordinates Roots
open scoped MatrixOrder
variable {I : Type} [Fintype I] (e : Equiv.Perm I)

def reorder : (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

theorem reorder_orthogonal : Orthogonal (reorder e) :=
  fun x => Equiv.sum_comp e (fun i => (x i)^2)

theorem reorder_closed {R : ℝ} {x : I → ℝ} (q : x ∈ closedBall 0 R) :
    reorder e x ∈ closedBall 0 R := by
  rw [mem_closedBall_zero_iff] at q ⊢
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans q)).mpr
    fun i => (norm_le_pi_norm x (e i)).trans q

theorem reorder_point {f g : (I → ℝ) → ℝ} {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid I}
    (p : Well G α c M V R L k f) (q : Well G α c M V R L k g)
    (h : ∀ x, g (reorder e x) = f x) :
    Hessian.Coordinates.point R g = reorder e (Hessian.Coordinates.point R f) := by
  have a := p.least (reorder_closed e.symm q.basin.mem)
  have b (x : I → ℝ) : reorder e (reorder e.symm x) = x :=
    funext fun i => congrArg x (e.symm_apply_apply i)
  rw [← h,← h (reorder e.symm _),b] at a
  exact (q.rigid (reorder_closed e p.basin.mem) a).symm

variable [DecidableEq I]

omit [Fintype I] in
theorem reorder_column (i j : I) :
    frameMatrix (reorder e) j (e i) = if j = i then 1 else 0 := by
  change axis (e i) (e j) = _
  by_cases t : j = i <;> simp [axis_at,t]

theorem reorder_entry (D : Mat I) (i : I) :
    ((frameMatrix (reorder e))ᴴ * D * frameMatrix (reorder e)) (e i) (e i) = D i i := by
  rw [Matrix.mul_apply,sum_eq_single i]
  · rw [reorder_column,ite_eq_left rfl,mul_one,Matrix.mul_apply,sum_eq_single i]
    · rw [Matrix.conjTranspose_apply,reorder_column,ite_eq_left rfl,star_one,one_mul]
    · intro j _ h
      rw [Matrix.conjTranspose_apply,reorder_column,ite_eq_right h,star_zero,zero_mul]
    simp
  · intro j _ h
    rw [reorder_column,ite_eq_right h,mul_zero]
  simp

theorem reorder_log {P D : Mat I} (p : P.PosDef)
    (d : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend (CFC.sqrt P) D t).det ≠ 0) (i : I) :
    diagonalLog ((frameMatrix (reorder e))ᴴ * P * frameMatrix (reorder e))
      ((frameMatrix (reorder e))ᴴ * D * frameMatrix (reorder e)) (e i) = diagonalLog P D i := by
  have h := reorder_orthogonal e
  have a : cfc log ((frameMatrix (reorder e))ᴴ * P * frameMatrix (reorder e)) =
      (frameMatrix (reorder e))ᴴ * (cfc log P) * frameMatrix (reorder e) :=
    (h.rotateMatrix_cfc p.isHermitian log).symm
  have l : logCorrection ((frameMatrix (reorder e))ᴴ * CFC.sqrt P * frameMatrix (reorder e))
      ((frameMatrix (reorder e))ᴴ * D * frameMatrix (reorder e)) =
      (frameMatrix (reorder e))ᴴ * logCorrection (CFC.sqrt P) D * frameMatrix (reorder e) :=
    h.rotateMatrix_logCorrection d
  simp only [diagonalLog,h.square_root p,a,l,reorder_entry]

end KSVacuum.Perturbed.Variance
