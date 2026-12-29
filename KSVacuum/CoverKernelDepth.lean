import KSVacuum.CoverKernelUniform
import KSVacuum.RectForceScale
import KSVacuum.RectResponseWell

/-!
# One period requirement for all classical and corrected stationary Hessians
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

variable {n m l : ℕ} {γ J B : ℝ} (w : Mesh.Window k)

def innerRadius := 3*w.core/4

theorem inner_pos : 0 < innerRadius w := by
  unfold innerRadius
  exact div_pos (mul_pos (by norm_num) w.core_pos) (by norm_num)

theorem inner_lt : innerRadius w < w.core := by
  unfold innerRadius
  linarith only [w.core_pos]

theorem inner_covers {x : ℝ} (e : x ≤ w.core/2) : x < innerRadius w := by
  unfold innerRadius
  linarith only [e,w.core_pos]

def fixedBudget (α R γ J : ℝ) :=
  effectiveBudget w (inner_pos w) (inner_lt w) (Mesh.jetConstant w 2) α R γ J 1

def widthCost (α R γ J B : ℝ) :=
  periodFloor (listRate k α γ) (fixedBudget w α R γ J) (Linearized.gapConstant k B)

def depth (α R γ J B : ℝ) :=
  max (Mesh.depthAt w α R γ J B) ⌈widthCost w α R γ J B⌉₊

attribute [local irreducible] fixedBudget widthCost Mesh.depthAt

theorem depth_bounds (s : Mesh.FitsWindow n m l (depth w α R γ J B)) :
    Mesh.FitsWindow n m l (Mesh.depthAt w α R γ J B) ∧
      widthCost w α R γ J B ≤ (shortest n m l:ℝ) := by
  refine ⟨s.mono (le_max_left _ _),(Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)⟩
  unfold Mesh.FitsWindow depth at s
  unfold shortest
  omega

end Physical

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


include q b a s e t y

theorem classical_uniform {σ : ℝ} (l : |σ| ≤ 1) :
    Realized (Sheets.grid P.location) (listRate k α γ)
      (effectiveBudget w h p C α R γ J 1) u
      (P.classical w Y H σ V) (classicalTower P w V h p Y H σ) := by
  have r := listRate_pos (show 0 < k by have := P.east.large; omega) a y
  have j := (corrections_realized P w V h p q b a s e 1).nonneg
  have o := (volume_realized P w V q b (e.trans p).le r).nonneg
  have t' := (higher_realized P w V h p q b a s e).nonneg
  apply (classical_realized P w V h p q b a s e t y σ).raise
  unfold effectiveBudget classicalBudget
  rw [abs_one,one_mul,one_mul]
  exact (add_le_add le_rfl (mul_le_of_le_one_left t' l)).trans
    (le_add_of_nonneg_right (add_nonneg j o))

end Physical

end KSVacuum.Hessian.Cover
