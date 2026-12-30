import KSVacuum.WeakQuotientOutput

/-!
# The star response on pure reserved rows determines the entire block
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

theorem resolve (x : Circle.Data N (S*d)) :
    x =
      let p := (h.chart τ R q).normalize x
      h.anchors.gradient (NeZero.pos d) τ R p.1 +
      h.basisStar τ R q p.2.1 + h.basisFree τ R q p.2.2 := by
  apply (h.chart τ R q).normalize.injective
  dsimp only
  rw [ForestChart.normalize_add,ForestChart.normalize_add,h.chart_gradient,
    basisStar,basisFree,MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply]
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

theorem star_identity (x : Circle.Data N (S*d))
    (r : ∀ x y, read (x+y) = read x + read y)
    (i : ∀ z, read (h.anchors.gradient (NeZero.pos d) τ R z) = 0)
    (s : ∀ v, read (h.basisStar τ R q v) = output q (batch P.Star (d:ℝ)⁻¹ v)) :
    ((h.blockData τ R q label m).block d (NeZero.pos d) x).2.1 = read x := by
  have b := congrArg read (h.resolve τ R q x)
  dsimp only at b
  rw [r,r,i,zero_add,s] at b
  rw [b]
  let p := (h.chart τ R q).normalize x
  change output q (batch P.Star (d:ℝ)⁻¹ p.2.1 +
    (output q).symm (read (h.basisFree τ R q p.2.2))) = _
  rw [output_add,MeasurableEquiv.apply_symm_apply]

theorem adapted
    (r : ∀ x y, read (x+y) = read x + read y)
    (i : ∀ z, read (h.anchors.gradient (NeZero.pos d) τ R z) = 0)
    (s : ∀ v, read (h.basisStar τ R q v) = output q (batch P.Star (d:ℝ)⁻¹ v))
    (u : ∀ g, read (h.crossing.place d (Circle.shift (NeZero.pos M) τ R g)) =
      Circle.shift (NeZero.pos M) τ R g) :
    Anchors.Adapted h.crossing (NeZero.pos d) τ R (h.blockData τ R q label m) read where
  forest_add := (h.chart τ R q).normalize_add
  potential := h.chart_gradient τ R q
  star x := h.star_identity τ R q label m x r i s
  fixed _ := rfl
  read_add := r
  internal := i
  reference := u

end Aligned

end KSVacuum.QuotientVolume.Torus
