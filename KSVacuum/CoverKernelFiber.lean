import KSVacuum.CoverKernelFree
import KSVacuum.CoverKernelCut
import KSVacuum.RectHessianRoot

/-!
# Actual forest-gauge reconstruction from independent lifted scalar variables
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


/-- Extend by zero beyond the finite neighbourhood of an individual link. -/
def access (e : Link) (i : P.Scalar) : (Vars P e → ℝ) →L[ℝ] ℝ :=
  if q : Rect.Near 5 (P.parentCell (reduce N M T e.1)) (P.location i)
  then ContinuousLinearMap.proj (⟨i,q⟩ : Vars P e) else 0

theorem access_norm (e : Link) (i : P.Scalar) : ‖access P e i‖ ≤ 1 := by
  apply (access P e i).opNorm_le_bound zero_le_one
  intro u
  rw [one_mul]
  unfold access
  split
  · exact norm_le_pi_norm _ _
  change ‖(0 : ℝ)‖ ≤ ‖u‖
  rw [norm_zero]
  exact norm_nonneg _

def insert (e : Link) (u : Vars P e → ℝ) (i : P.Scalar) :=
  clipped h p (access P e i u)

def restored (e : Link) (u : Vars P e → ℝ) :=
  P.fields w V (P.bundle (insert P w h p e u)) (edge N M T e)

theorem insert_range (e : Link) (u : Vars P e → ℝ) :
    ‖insert P w h p e u‖ ≤ w.core :=
  (pi_norm_le_iff_of_nonneg w.core_pos.le).mpr fun _ => clip_range h p _

theorem restored_eq (u : P.Scalar → ℝ) (a : ‖u‖ ≤ δ) :
    field (free P) (restored P w V h p) u = periodic (P.fields w V (P.bundle u)) := by
  funext e
  unfold field restored periodic
  apply P.fields_local w _ (fun _ _ => rfl)
  intro i q
  funext j
  have b : Rect.Near 5 (P.parentCell (reduce N M T e.1)) (P.location (i,j)) := q
  rw [Mesh.bundle_at,Mesh.bundle_at,insert,access,dite_eq_left b]
  exact clip_exact h p _ ((norm_le_pi_norm u (i,j)).trans a)

theorem restored_link (q : Jets.Bounds w r C) (a : Rect.Curvature V w.parent)
    (u : Jets.Control r (clipped h p) 1 D) (e : Link) :
    Jets.Link r (restored P w V h p e) (composedCost r (Mesh.rate k r C) D) := by
  let U (z : P.Scalar → ℝ) := P.fields w V (P.bundle z) (edge N M T e)
  refine composed_link (U:=U) (g:=insert P w h p e) ?_ (fun y =>
    P.free_rate w q a (insert_range P w h p e y) _)
  intro y
  refine Jets.assemble zero_le_one u.scale (fun i => ?_)
  exact (u.pull (access P e i) (access_norm P e i)).at_point y

theorem restored_uniform (q : Jets.Bounds w r C) (a : Rect.Curvature V w.parent) :
    ∃ D, ∀ e, Jets.Link r (restored P w V h p e) D := by
  obtain ⟨D,_,b⟩ := clip_uniform r h p (min_le_left _ _)
  exact ⟨_,restored_link P w V h p q a b⟩

end Physical

end KSVacuum.Hessian.Cover
