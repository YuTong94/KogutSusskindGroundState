import KSVacuum.CoverKernelPhysicalMatrix
import KSVacuum.CoverKernelSums

/-!
# A realized cover action for each represented physical coefficient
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

variable {A : Coefficient d} (q : Jets.Bounds w 2 C) (b : Rect.Curvature V w.parent)
    (a : 0 < α) (s : Controlled A α R)

variable {u : P.Scalar → ℝ} (e : ‖u‖ < δ)

include q b a s e
theorem action_realized :
    Realized (Sheets.grid P.location) (rate k α) (costOn w h p d C α R)
      u (actionOn P w V A) (fun r => tiledAction P w V h p A (r+1)) := by
  have t := all_stencils P (links P w V h p q b) (Jets.logs 2).choose_spec a s
  have y : ContDiff ℝ 2 (extended P w V h p A) := (t.periodic (layout P d)).regular
  refine ⟨y.contDiffAt.congr_of_eventuallyEq (extended_germ P w V h p a s e).symm,
    fun r => (t.tiled (layout P d) (r+1)).regular.contDiffAt,
    kernel P w V h p A u,kernel_rows P w V h p q b a s u,
    full_invariant _ _ _,kernel_periodic P w V h p q b a s e,
    fun r => kernel_tiled P w V h p q b a s (r+1) u⟩

end Physical

end KSVacuum.Hessian.Cover
