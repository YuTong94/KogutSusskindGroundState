import KSVacuum.CoverKernelDepth
import KSVacuum.CoverKernelCalculus

/-!
# From the finite stationary well to one coercive physical Hessian on the cover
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

def AtPoint (α R γ J B : ℝ) (F : (P.Scalar → ℝ) → ℝ) (U : Tower P.Scalar) : Prop :=
  ∃ K, Lifted P.location (listRate k α γ) (Linearized.gapConstant k B/2)
    (fixedBudget w α R γ J) (Mesh.multiplicity k*8) (P.stationaryAt w α R γ J B F) F U K

theorem station (h : Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B)
      (Mesh.rowCost w α R γ J) (Mesh.multiplicity k*8) (Mesh.freeRadius w α R γ J B)
      (Mesh.variationBound w α R γ J) 3 F)
    (size : widthCost w α R γ J B ≤ (shortest n m l:ℝ)) (a : 0 < α) (y : 0 < γ)
    (r : ∀ u, ‖u‖ < innerRadius w → Realized (Sheets.grid P.location)
      (listRate k α γ) (fixedBudget w α R γ J) u F U) :
    AtPoint P w α R γ J B F U := by
  have e := inner_covers w (h.half.trans
    (div_le_div_of_nonneg_right (Mesh.below_core ..) (by norm_num)))
  exact (r _ e).lifted P.code P.location_injective
    (listRate_pos (show 0 < k by have := P.east.large; omega) a y)
    h.localized.gap h.localized.positive size

end Physical

end KSVacuum.Hessian.Cover
