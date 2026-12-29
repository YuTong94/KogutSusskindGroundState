import KSVacuum.CoverKernelEffective
import KSVacuum.CoverKernelSingleLog

/-!
# An effective-action row budget independent of the small spacing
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


include q b a s e
theorem correction_bounded {z : ℝ} (l : |z| ≤ 1) :
    correctionBudget w h p C α R z ≤ correctionBudget w h p C α R 1 := by
  refine sum_le_sum fun j hj => ?_
  obtain ⟨j₀,j₁⟩ := mem_Icc.mp hj
  rw [one_pow,abs_one,one_mul]
  apply mul_le_of_le_one_left _ (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) l)
  refine sum_nonneg fun i hi => ?_
  obtain ⟨i₀,i₁⟩ := mem_Icc.mp hi
  have v := s j i (by unfold KSVacuum.Local.Listed; omega) (by simp; omega)
  exact (action_realized P w V h p q b a v e).nonneg

include t y
theorem effective_uniform {z : ℝ} (nz : z ≠ 0) (l : |z| ≤ 1) :
    Realized (Sheets.grid P.location) (listRate k α γ)
      (effectiveBudget w h p C α R γ J 1) u
      (P.effective w Y H z V) (effectiveTower P w V h p Y H z) := by
  have r := listRate_pos (show 0 < k by have := P.east.large; omega) a y
  have j := (corrections_realized P w V h p q b a s e z).nonneg
  have o := (volume_realized P w V q b (e.trans p).le r).nonneg
  apply (effective_realized P w V h p q b a s e t y nz).raise
  unfold effectiveBudget
  rw [abs_one,one_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (add_nonneg j o) l).trans
    (add_le_add (correction_bounded P w V h p q b a s e l) le_rfl))

end Physical

end KSVacuum.Hessian.Cover
