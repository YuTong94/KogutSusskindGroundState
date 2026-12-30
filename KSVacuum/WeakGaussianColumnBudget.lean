import KSVacuum.WeakGaussianUnwindRows
import KSVacuum.WeakGaussianStencil
import KSVacuum.RectHessianCounting
import KSVacuum.VarianceSymmetryNear

/-!
# Column support and size on the two-layer base mesh
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog
variable {d n m l q N M T W : ℕ}
  [NeZero N] [NeZero M] [NeZero W] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  (h : MeshTiling P Q) (hl : l = q*2)

open Uneven.Slab.Elliptic.Exhaustion
variable (hq : 0 < q) (straight : ∀ i, Q.time.axis.t i = i*d)

open TreeChart Hessian.Cover
variable (w : Window d)

def columnWeight (P : Mesh d N M W n m 2) (p : Index) (i : P.Residual) (v : Vert N M W) :=
  exp (-1 * P.siteDist (P.parentCell ((linkAt N M W p).1 + v)) (i,0))

omit [NeZero T] [NeZero l] in
theorem column_mass (p : Index) (i : P.Residual) :
    Mass (columnWeight P p i) (cellCost d 1) := by
  refine ⟨fun _ => (exp_pos _).le,hasSum_fintype _ |>.summable,?_⟩
  rw [tsum_fintype]
  exact (Equiv.sum_comp (Equiv.addLeft (linkAt N M W p).1) (fun v =>
    exp (-1 * P.siteDist (P.parentCell v) (i,0)))).le.trans (P.root_sum
      (show (0:ℝ) < 1 by norm_num) (i,0))

theorem column_support (p : Index) (v : Vert N M W) (z : P.Residual × ℤ)
    (a : unwound h hl hq w (link root p v) z ≠ 0) :
    1 ≤ exp 5 * columnWeight P p z.1 v := by
  have b := (unwound_active h hl hq w a).2
  have e := (h.parent.dist _ _).trans ((torus_iff ..).mpr
    (coefficient_support Q w _ _ b))
  have x : h.residual (slot h hl hq z) = z.1 :=
    congrArg Prod.fst ((labels h hl).apply_symm_apply (z.1,residue hq z.2))
  have f : h.child.vertex (linkAt N M T (link root p v)).1 =
      (linkAt N M W p).1 + v := by
    rw [linkAt,h.child.vertex_project]
    conv_rhs => rhs; rw [← root_projects v]
    simp [linkAt,link,Energy.Flow.origin,Energy.offset,TreeChart.project]
  rw [h.cell,f,h.address,x] at e
  have d : (P.siteDist (P.parentCell ((linkAt N M W p).1 + v)) (z.1,0) : ℝ) ≤ 5 := by
    exact_mod_cast (show P.siteDist (P.parentCell ((linkAt N M W p).1 + v)) (z.1,0) ≤ 5 from e)
  rw [columnWeight,← exp_add,one_le_exp_iff]
  linarith

end Cells

end KSVacuum.Weak.Gaussian
