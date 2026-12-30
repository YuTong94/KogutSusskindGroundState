import KSVacuum.WeakQuotientResolve
import KSVacuum.WeakQuotientSum

/-!
# The full-space representative with zero forest block
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

namespace Aligned
open KSVacuum.QuotientVolume.Star
variable (h : Aligned P) (τ : Fin S → Fin S) (R : Circle.Twist S) (q : Frames P.Star)
    {K : Type} [Fintype K] (label : K ≃ FreeSlots P)
    {read : Circle.Data N (S*d) → Circle.Data M S} (m : Measurable read)

theorem forest_zero (x : Circle.Data N (S*d))
    (p : ((h.chart τ R q).normalize x).1 = 0) :
    (h.chart τ R q).layout x = (h.chart τ R q).normalize x := by
  let f := h.chart τ R q
  let u := f.branch.rowsEquiv.symm (f.layout x).1
  have e : u = 0 := p
  have t : f.branch.rowsEquiv 0 = 0 := map_zero f.branch.matrix
  have z : (f.layout x).1 = 0 :=
    (f.branch.rowsEquiv.apply_symm_apply _).symm.trans
      ((congrArg f.branch.rowsEquiv e).trans t)
  have s : f.gradient 0 = 0 := map_zero (h.anchors.incidence (NeZero.pos d) τ R)
  have r : f.layout 0 = 0 := by
    have a := f.layout_add 0 0
    rw [add_zero] at a
    exact left_eq_add.mp a
  change f.layout x = (u,(f.layout x).2 - (f.layout (f.gradient u)).2)
  rw [e,s,r,Prod.snd_zero,sub_zero,← z]

theorem forest_rows (x : Circle.Data N (S*d))
    (p : ((h.chart τ R q).normalize x).1 = 0) :
    Labels.label h.indices x =
      (0,q.change.symm ((h.chart τ R q).normalize x).2.1,
        ((h.chart τ R q).normalize x).2.2) := by
  have w := h.forest_zero τ R q x p
  have t := congrArg Prod.fst w
  rw [p] at t
  rw [← w]
  change _ = (0,q.change.symm (q.change (Labels.label h.indices x).2.1),
    (Labels.label h.indices x).2.2)
  rw [MeasurableEquiv.symm_apply_apply]
  exact Prod.ext t rfl

theorem basis_rows (v : Batch P.Star) :
    Labels.label h.indices (h.basisStar τ R q v) = (0,q.change.symm v,0) := by
  have e : (h.chart τ R q).normalize (h.basisStar τ R q v) = (0,v,0) :=
    MeasurableEquiv.apply_symm_apply _ _
  rw [h.forest_rows τ R q _ (congrArg Prod.fst e),e]

theorem free_rows (u : FreeSlots P → ℝ) :
    Labels.label h.indices (h.basisFree τ R q u) = (0,0,u) := by
  have e : (h.chart τ R q).normalize (h.basisFree τ R q u) = (0,0,u) :=
    MeasurableEquiv.apply_symm_apply _ _
  rw [h.forest_rows τ R q _ (congrArg Prod.fst e),e]
  exact Prod.ext rfl (Prod.ext q.inverse.zero rfl)

end Aligned

end KSVacuum.QuotientVolume.Torus
