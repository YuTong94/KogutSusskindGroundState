import KSVacuum.WeakQuotientHorizontal
import KSVacuum.WeakQuotientPlane
import KSVacuum.WeakMaxwellRecover

/-!
# The spatial plane of a twisted coarse readout
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open scoped Quaternion
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open QuotientVolume

variable {d N T n l : ℕ} (P : Mesh d N N T n n l) (g : KSVacuum.Grid N n)
    (x : ∀ j, P.east.axis.t j = g.knot j)
    (y : ∀ j, P.north.axis.t j = g.knot j)
    (s : ∀ j, P.time.axis.t j = j*d)
include x y s in
theorem horizontal_block (e : g.pitch = d) (A : Index → ℍ) (t : ℤ) :
    horizontal (readCover P A) t = Linear.block g (horizontal A (t*d)) := by
  subst d
  funext v i
  change avg (fun z : Sample g.pitch => bypass A (blockOrigin P (t,v)) (Slices.axis i)
    (KSVacuum.shift z.1) (KSVacuum.shift z.2) (blockSpan P (t,v) (Slices.axis i))) = _
  rw [Linear.block]
  apply congrArg avg
  funext a
  have q : ((blockSpan P (t,v) (Slices.axis i)):ℤ) = g.span v i := by
    cases i
    · change ((P.east.axis.t (v.1+1) - P.east.axis.t v.1).toNat:ℤ) = _
      rw [x,x]
      exact Int.toNat_of_nonneg (g.span_pos v .x).le
    change ((P.north.axis.t (v.2+1) - P.north.axis.t v.2).toNat:ℤ) = _
    rw [y,y]
    exact Int.toNat_of_nonneg (g.span_pos v .y).le
  have p : blockOrigin P (t,v) = (t * g.pitch,g.anchor v) := by
    simp only [blockOrigin,Grid.anchor,x,y,s]
  rw [p,q,bypass_horizontal]
  rfl

variable [NeZero N] [NeZero T] [NeZero n] [NeZero l]
include x y s in
theorem plane_block (e : g.pitch = d) (hn : 0 < N) (hp : 0 < n) (Ω : GroupQ)
    (A : Circle.Data N T) (i : Fin l) (j : Fin T) (p : j.val = i.val*d) :
    Circle.plane hp (readCircle P Ω A) i = Linear.block g (Circle.plane hn A j) := by
  have u (B : Circle.Data n l) :
      Circle.plane hp B i = horizontal (unfoldField Ω (fromCircle B)) i.val :=
    funext fun v => funext fun a => (Circle.unfold_plane hp Ω B i v a).symm
  have w : Circle.plane hn A j = horizontal (unfoldField Ω (fromCircle A)) j.val :=
    funext fun v => funext fun a => (Circle.unfold_plane hn Ω A j v a).symm
  rw [u,fromCircle_read,unfold_read,horizontal_block P g x y s e,w,p,Nat.cast_mul]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
