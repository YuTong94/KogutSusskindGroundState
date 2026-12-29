import KSVacuum.CoverKernelDiagonalLog
import KSVacuum.CoverKernelSpectrum

/-!
# The chart determinant built from a Hessian and an additive Jacobian perturbation
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Perturbed.Variance.Roots
open scoped MatrixOrder
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {c V : ℝ} {k : ℕ}

variable [Countable X]

/-- The Jacobian is the principal root plus the lifted correction B.
The same scalar kernel works simultaneously on all compatible finite quotients. -/
theorem Coercive.chart (h : Coercive G α c C V k A)
    (b : Rows G (decay α c C/2) D B)
    (small : inverseMass (bill V α c C k) * D < 1) :
    ∃ J, Rows G (decay α c C/2)
      (totalCost ((C+1)*bill V α c C k) (inverseMass (bill V α c C k)*D)) J ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (q : Period X I), q.Compatible A →
        q.Compatible B → (q.matrix A).IsHermitian →
        let H := q.matrix A
        let N := CFC.sqrt H + q.matrix B
        q.Compatible J ∧ (∀ i, q.matrix J i i = diagonalLog H N i) ∧
        ∀ P, q.Separated G P → |log |N.det| - q.fundamental J| ≤
          Fintype.card I * (exp (-(decay α c C/2)*P) *
            totalCost ((C+1)*bill V α c C k) (inverseMass (bill V α c C k)*D)) := by
  obtain ⟨R,u,v⟩ := h.inverse_roots
  obtain ⟨L,w,y⟩ := h.logs
  have r := u.product b
  refine ⟨total L (comp R B),total_rows w r small,?_⟩
  intro I _ _ q j l p
  have d := h.posDef j p
  obtain ⟨f,_,g⟩ := v I q j
  obtain ⟨z,k⟩ := y I q j
  have m := Period.Compatible.product u b f l
  have e : CFC.sqrt (q.matrix A) + q.matrix B - CFC.sqrt (q.matrix A) =
      CFC.sqrt (q.matrix A) * q.matrix (comp R B) := by
    rw [add_sub_cancel_left,q.product u b l,(g d).1,← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (root_nonsingular d)),one_mul]
  exact ⟨z.affine_compatible (correction_compatible r small m) w (r.correction_rows small) _ _,
    total_entry w r small m (k d) d e,fun _ s => total_trace w r small m (k d) d e s⟩

end KSVacuum.Hessian.Cover
