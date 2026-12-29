import KSVacuum.CoverKernelTerms

/-!
# The full summable cover Hessian of a physical coefficient list entry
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


/-- Constants depend on the cutoff, pitch and jet estimates, uniformly over the periods. -/
def linkBudget {k : ℕ} (w : Mesh.Window k) {δ : ℝ} (h : 0 < δ) (p : δ < w.core) (C : ℝ) :=
  composedCost 2 (Mesh.rate k 2 C) (clip_uniform 2 h p (min_le_left _ _)).choose

def costOn {k : ℕ} (w : Mesh.Window k) {δ : ℝ} (h : 0 < δ) (p : δ < w.core)
    (d : ℕ) (C α R : ℝ) :=
  bound k d (Jets.logs 2).choose (linkBudget w h p C) α R

include q b

theorem links (e : Link) :
    Jets.Link 2 (restored P w V h p e) (linkBudget w h p C) :=
  restored_link P w V h p q b (clip_uniform 2 h p (min_le_left _ _)).choose_spec.2 e

include a s
theorem charged_rows (u : P.Scalar → ℝ) (i : P.Scalar) :
    Mass (fun t => Sheets.price P.location (rate k α) (layout P d t)
      (monomials P (restored P w V h p) A t) u i) (costOn w h p d C α R) :=
  price_mass P (links P w V h p q b) (Jets.logs 2).choose_spec a s u i

theorem kernel_rows (u : P.Scalar → ℝ) :
    Rows (Sheets.grid P.location) (rate k α) (costOn w h p d C α R)
      (kernel P w V h p A u) := by
  obtain ⟨i,_⟩ := P.location_surjective 0
  have m := charged_rows P w V h p q b a s u
  exact (billed_hessian (rate_pos a (show 0 < k by have := P.east.large; omega)).le
    (m i).pos m).rows

theorem kernel_periodic {u : P.Scalar → ℝ} (e : ‖u‖ < δ) :
    (quotient P.Scalar).matrix (kernel P w V h p A u) =
      Coordinates.matrix (actionOn P w V A) u := by
  have t := all_stencils P (links P w V h p q b) (Jets.logs 2).choose_spec a s
  have z := kernel_rows P w V h p q b a s u
  rw [← extended_matrix P w V h p a s e]
  exact full_periodic (fun t' i => (t.smooth t' i).contDiffAt) z.rate z.pos
    (charged_rows P w V h p q b a s u) (t.periodic _)

theorem kernel_tiled (r : ℕ) [NeZero r] (u : P.Scalar → ℝ) :
    (box P.Scalar r).matrix (kernel P w V h p A u) =
      Coordinates.matrix (tiledAction P w V h p A r) (fun i => u i.1) := by
  have t := all_stencils P (links P w V h p q b) (Jets.logs 2).choose_spec a s
  have z := kernel_rows P w V h p q b a s u
  exact full_tiled (fun t' i => (t.smooth t' i).contDiffAt) z.rate z.pos
    (charged_rows P w V h p q b a s u) r (t.tiled _ _)

end Physical

end KSVacuum.Hessian.Cover
