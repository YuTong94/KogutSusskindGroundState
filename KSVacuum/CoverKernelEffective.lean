import KSVacuum.CoverKernelClassical
import KSVacuum.CoverKernelDensity
import KSVacuum.CoverKernelRealizedLog

/-!
# The true effective Hessian, including the logarithmic Haar Jacobian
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

variable (w : Mesh.Window k) (V : Edge n m l → GroupQ)
    {δ : ℝ} (h : 0 < δ) (p : δ < w.core)

open Energy.Flow
variable {g f : Uneven.AxisMap d} {γ c J K : ℝ} {Y : Responses g f c}
    {H : Entries} {u : P.Scalar → ℝ}
    (q : Jets.Bounds w 2 C) (b : Rect.Curvature V w.parent)
    (a : 0 < α) (s : Series.Admissible H α R) (e : ‖u‖ < δ)
    (t : Assignment Y γ J K) (y : 0 < γ)


def effectiveBudget (C α R γ J z : ℝ) :=
  classicalBudget w h p C α R γ J 1 + |z| *
    (correctionBudget w h p C α R z + volumeBudget k (listRate k α γ) C)

def effectiveTower (Y : Responses g f c) (H : Entries) (z : ℝ) : Tower P.Scalar := fun r x =>
  classicalTower P w V h p Y H 1 r x + z *
    (correctionTower P w V h p H z r x - volumeTower P w V r x)

include q b a s e t y
theorem effective_realized {z : ℝ} (nz : z ≠ 0) :
    Realized (Sheets.grid P.location) (listRate k α γ)
      (effectiveBudget w h p C α R γ J z) u
      (P.effective w Y H z V) (effectiveTower P w V h p Y H z) := by
  have r := listRate_pos (show 0 < k by have := P.east.large; omega) a y
  have v := classical_realized P w V h p q b a s e t y 1
  have j := (corrections_realized P w V h p q b a s e z).lower r.le (min_le_left _ _)
  have o := volume_realized P w V q b (e.trans p).le r
  have t' : P.effective w Y H z V = fun x => P.classical w Y H 1 V x +
      z * (corrections H z (P.fields w V (P.bundle x)) - P.logVolume w V x) := by
    funext x
    exact Jets.split_energy P w z nz V (P.bundle x)
  rw [t']
  exact v.add ((j.sub o).scale z)

attribute [local irreducible] effectiveBudget effectiveTower Mesh.effective listRate
open scoped MatrixOrder
theorem effective_tiled_log {z c₀ : ℝ} (nz : z ≠ 0) (g₀ : 0 < c₀)
    (gap : ∀ r, Cube.Matrix.Lower (Coordinates.matrix (effectiveTower P w V h p Y H z r)
      (fun i => u i.1)) c₀) :
    let F := Coordinates.matrix (P.effective w Y H z V) u
    let L := effectiveBudget w h p C α R γ J z
    let η := listRate k α γ
    let B := (L+1)*bill (Mesh.multiplicity k*8) η c₀ L 3
    F.PosDef ∧ ∃ K, Rows (Sheets.grid P.location) (decay η c₀ L/2) B K ∧
      (quotient P.Scalar).matrix K = cfc log F ∧
      |log F.det - (quotient P.Scalar).fundamental K| ≤ Fintype.card P.Scalar *
        (exp (-(decay η c₀ L/2)*(shortest n m l:ℝ))*B) := by
  have r := listRate_pos (show 0 < k by have := P.east.large; omega) a y
  have o := effective_realized P w V h p q b a s e t y nz
  exact o.logarithm P.code P.location_injective r g₀ gap

end Physical

end KSVacuum.Hessian.Cover
