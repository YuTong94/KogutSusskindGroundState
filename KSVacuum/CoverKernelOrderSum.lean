import KSVacuum.CoverKernelBulk
import KSVacuum.VarianceSymmetryOrders

/-!
# Reduction of the finite cell comparison to one estimate per marked root
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Cover
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n m l → GroupQ)


theorem sum_cell (v : Vert n' m' l') (F : P.BulkRoot → ℝ) :
    ∑ i ∈ Q.rootsAt v, F (h.bulk i) = ∑ j ∈ P.rootsAt (h.parent.vertex v), F j := by
  refine sum_bij (fun i _ => h.bulk i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [rootsAt,mem_filter,mem_univ,true_and] at hi ⊢
    rw [← h.bulk_cell,hi]
  · intro i hi j hj e
    exact h.bulk_unique ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
  intro i hi
  obtain ⟨j,e,p⟩ := h.bulk_exists i v (mem_filter.mp hi).2
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩,p⟩

theorem sum_error (v : Vert n' m' l') (F : P.BulkRoot → ℝ) (H : Q.BulkRoot → ℝ) {E : ℝ}
    (e : 0 ≤ E) (s : ∀ i, |F (h.bulk i) - H i| ≤ E) :
    |∑ i ∈ P.rootsAt (h.parent.vertex v), F i - ∑ i ∈ Q.rootsAt v, H i| ≤
      bulkMultiplicity k * E := by
  rw [← h.sum_cell,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => s i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Q.rootsAt_count v) e

theorem order_error (v : Vert n' m' l') {j : ℕ} {E : ℝ} (e : 0 ≤ E)
    (s : ∀ i, |P.bulkRootCoefficient w α A γ J B D G V (h.bulk i) j -
      Q.bulkRootCoefficient w α A γ J B D G (V ∘ h.parent.edge) i j| ≤ E) :
    |P.parentOrder w α A γ J B D G V (j+1) (h.parent.vertex v) -
      Q.parentOrder w α A γ J B D G (V ∘ h.parent.edge) (j+1) v| ≤ bulkMultiplicity k * E :=
  h.sum_error v (fun i => P.bulkRootCoefficient w α A γ J B D G V i j)
    (fun i => Q.bulkRootCoefficient w α A γ J B D G (V ∘ h.parent.edge) i j) e s

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
