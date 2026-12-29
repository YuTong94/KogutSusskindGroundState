import KSVacuum.CoverKernelFirst

/-!
# The determinant block at two physical periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {n m l : ℕ} (P : Mesh k N M T n m l)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

open Energy.Flow Coordinates
open scoped MatrixOrder
open Perturbed.Variance Perturbed.Variance.Roots
variable (w : Mesh.Window k) {γ J B : ℝ}
variable (V : Edge n m l → GroupQ) {g f : Uneven.AxisMap d} {c β δ : ℝ} {X Y : ℕ}
    {Y₀ : Responses g f c} {G : Entries}

variable {N' M' T' n' m' l' : ℕ} (Q : Mesh k N' M' T' n' m' l')
    [NeZero n'] [NeZero m'] [NeZero l'] [NeZero N'] [NeZero M'] [NeZero T']
    (W : Edge n' m' l' → GroupQ) {L : ℝ}


def firstRate (α R γ J B : ℝ) :=
  decay (2*min α γ) (Linearized.gapConstant k B) (Mesh.rowCost w α R γ J)/2

def firstPrice (α R γ J B : ℝ) :=
  let M := Mesh.rowCost w α R γ J
  3*((1/2:ℝ)*((M+1)*bill (Mesh.multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B) M 3))

variable {P Q w V W}
variable (a : First P w V α R γ J B Y₀ G)
include a

theorem First.price :
    0 < firstRate w α R γ J B ∧ 0 ≤ firstPrice w α R γ J B := by
  refine ⟨half_pos a.localize.range.1,?_⟩
  exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (mul_nonneg (add_nonneg a.localize.size zero_le_one)
      (a.localize.bill_nonneg (by positivity) 3)))

theorem First.compare_chart (b : First Q w W α R γ J B Y₀ G)
    (ρ : Q.Residual → P.Residual)
    (s : Apart (fun i : Q.Scalar => (ρ i.1,i.2)) Q.scalarGrid L)
    (t : Intertwines (fun i : Q.Scalar => (ρ i.1,i.2))
      (P.saddleHessian w α R γ J B Y₀ G V) (Q.saddleHessian w α R γ J B Y₀ G W))
    (i : Q.Residual) :
    |P.bulkRootCoefficient w α R γ J B Y₀ G V (.inr (ρ i)) 0 -
      Q.bulkRootCoefficient w α R γ J B Y₀ G W (.inr i) 0| ≤
      firstPrice w α R γ J B * exp (-firstRate w α R γ J B*L) := by
  rw [a.chart,b.chart,← sum_sub_distrib]
  let E := exp (-firstRate w α R γ J B*L)
  let D := (Mesh.rowCost w α R γ J+1)*bill (Mesh.multiplicity k*8)
    (2*min α γ) (Linearized.gapConstant k B) (Mesh.rowCost w α R γ J) 3
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _j : Fin 3, (1/2:ℝ)*(E*D)) ?_ ?_)
  · refine sum_le_sum fun j _ => ?_
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
    exact mul_le_mul_of_nonneg_left
      (t.log_error s a.positive b.positive b.localize (Q.volume 0).2 (by positivity) (i,j))
      (by norm_num)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (3:ℕ) * ((1/2:ℝ)*(E*D)) ≤ (3*((1/2:ℝ)*D))*E
  norm_num
  exact le_of_eq (by ring)

end Physical

end KSVacuum.Hessian.Cover
