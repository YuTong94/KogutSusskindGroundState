import KSVacuum.CoverKernelPhysicalWell
import KSVacuum.CoverKernelRate

/-!
# Periodization and finite-size error at the physical stationary point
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
variable (w : Mesh.Window k) {γ J B : ℝ} {F : (P.Scalar → ℝ) → ℝ} {U : Tower P.Scalar}

attribute [local irreducible] Mesh.totalCost Mesh.supplementCost Mesh.forceLimit Mesh.tolerance

open scoped MatrixOrder

def exponent (α R γ J B : ℝ) :=
  decay (listRate k α γ) (Linearized.gapConstant k B / 2) (fixedBudget w α R γ J)

def logBill (α R γ J B : ℝ) :=
  let C := fixedBudget w α R γ J
  (C+1)*bill (Mesh.multiplicity k*8) (listRate k α γ) (Linearized.gapConstant k B / 2) C 3

def center (α R γ J B : ℝ) (F : (P.Scalar → ℝ) → ℝ) :=
  Coordinates.matrix F (P.stationaryAt w α R γ J B F)

def LogLift (α R γ J B : ℝ) (F : (P.Scalar → ℝ) → ℝ) (U : Tower P.Scalar)
    (L : Lift P.Scalar → Lift P.Scalar → ℝ) :=
  Represents (Sheets.grid P.location) (exponent w α R γ J B/2) (logBill w α R γ J B)
    (cfc log (center P w α R γ J B F))
    (fun r => cfc log (Coordinates.matrix (U r)
      (fun i => P.stationaryAt w α R γ J B F i.1))) L

variable {P w}
variable (h : AtPoint P w α R γ J B F U)
include h

theorem AtPoint.logarithm :
    0 < exponent w α R γ J B ∧ (center P w α R γ J B F).PosDef ∧
    ∃ L, LogLift P w α R γ J B F U L := by
  obtain ⟨K,q⟩ := h
  exact ⟨pos_of_mul_pos_left (show 0 < exponent w α R γ J B * (2:ℝ)⁻¹ by
    rw [← div_eq_mul_inv]
    exact q.coercive.exponent.1) (by norm_num),q.positive,q.logarithm⟩

attribute [local irreducible] center exponent logBill

theorem AtPoint.error :
    let H := center P w α R γ J B F
    let E := exp (-(exponent w α R γ J B/2)*(shortest n m l:ℝ))*logBill w α R γ J B
    ∃ L, LogLift P w α R γ J B F U L ∧
      (∀ i, |cfc log H i i - L (i,0) (i,0)| ≤ E) ∧
      |log H.det - (quotient P.Scalar).fundamental L| ≤ Fintype.card P.Scalar * E := by
  obtain ⟨_,q,L,b⟩ := h.logarithm
  dsimp only
  refine ⟨L,b,?_,?_⟩
  · intro i
    rw [← b.base]
    exact (quotient P.Scalar).diagonal_bound b.rows (separated P.location) i
  rw [← log_trace q,← b.base]
  exact (quotient P.Scalar).trace_bound b.rows (separated P.location)

end Physical

end KSVacuum.Hessian.Cover
