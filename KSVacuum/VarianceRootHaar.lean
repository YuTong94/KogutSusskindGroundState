import KSVacuum.RectHessianDensity

/-!
# One root per star or free link in the Haar logarithm
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core) (q : Bounds w r C) (p : 0 < α)

def haarRoot (w : Window k) (V : Edge n m l → GroupQ) (t : P.Star ⊕ P.Residual)
    (u : P.Scalar → ℝ) :=
  Sum.elim (fun s => starLog w (P.parameters s V (P.bundle u)))
    (fun e => singleLog (P.bundle u e)) t

def haarCell : P.Star ⊕ P.Residual → Vert n m l :=
  Sum.elim Subtype.val P.address

include b h in
theorem haar_sum :
    ∑ t, P.haarRoot w V t u = P.logVolume w V u := by
  rw [Fintype.sum_sum_type]
  exact (P.volume_eq b (P.in_cube w h)).symm

def haarPrice (k r : ℕ) (C : ℝ) := max (logCost k r C) (r.factorial*C)

include q in
theorem haar_short (t : P.Star ⊕ P.Residual) :
    P.Short (P.haarCell t) w r (haarPrice k r C) (fun V => P.haarRoot w V t) := by
  cases t with
  | inl s =>
    have d := P.star_short q s
    exact ⟨d.nonneg.trans (le_max_left ..),d.smooth,
      fun b h => (d.bound b h).trans (le_max_left ..),d.local_eq⟩
  | inr e =>
    have d := P.single_short q e
    exact ⟨d.nonneg.trans (le_max_right ..),d.smooth,
      fun b h => (d.bound b h).trans (le_max_right ..),d.local_eq⟩

include p in
theorem haar_shell (i : P.Scalar) :
    ∑ t, exp (-α*P.siteDist (P.haarCell t) i) ≤ price 8 (2*α) 3 + 3 * cellCost k α := by
  rw [Fintype.sum_sum_type]
  exact add_le_add (P.star_sum p i) (P.free_sum p i)

end KSVacuum.Haar.Forest.Rect.Mesh
