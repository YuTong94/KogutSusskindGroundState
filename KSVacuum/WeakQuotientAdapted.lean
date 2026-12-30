import KSVacuum.WeakQuotientShear
import KSVacuum.WeakQuotientLaw

/-!
# Local covariance conditions for the forest and the star output
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval.Anchors

open Haar KSVacuum.QuotientVolume.Circle
open scoped ENNReal
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M} {a : Anchors hn hm}
    {I J Z : Type} [Fintype I] [Fintype J] [MeasureSpace Z]
    {hd : 0 < d} {τ : Fin S → Fin S} {R : Twist S} {w : a.Crossings}
    {b : Block.Data I J (a.Lost S d → ℝ) (Data N (S*d)) (Data M S) Z}
    {read : Data N (S*d) → Data M S}

/-- The tree chart records the internal gradient, the six-link matrix
computes the readout, and the subtraction uses the forest-fixed reference.
The readout is required to telescope for internal gradients and the
reference of a coarse gauge direction. -/
structure Adapted (w : a.Crossings) (hd : 0 < d)
    (τ : Fin S → Fin S) (R : Twist S)
    (b : Block.Data I J (a.Lost S d → ℝ) (Data N (S*d)) (Data M S) Z)
    (read : Data N (S*d) → Data M S) : Prop where
  forest_add : ∀ x y, b.forest (x+y) = b.forest x + b.forest y
  potential : ∀ p, b.forest (a.gradient hd τ R p) = (p,0,0)
  star : ∀ x, (b.block d hd x).2.1 = read x
  fixed : ∀ y, b.reference y = (b.forest (w.place d (b.coarse y))).2.2
  read_add : ∀ x y, read (x+y) = read x + read y
  internal : ∀ p, read (a.gradient hd τ R p) = 0
  reference : ∀ g, read (w.place d (Circle.shift hm τ R g)) = Circle.shift hm τ R g

namespace Adapted
variable (h : Adapted w hd τ R b read)

include h in
theorem readout (x : Data N (S*d)) (u : P N (S*d)) :
    read (x + Circle.shift hn (advance hd τ) (rotate R d) u) =
      read x + Circle.shift hm τ R (a.factor S hd u).2 := by
  rw [w.redundant hd,h.read_add,h.read_add,h.internal,zero_add,h.reference]

include h in
theorem block (x : Data N (S*d)) :
    b.block d hd x =
      ((b.forest x).1,read x,b.free ((b.forest x).2.2 -
       (b.forest (w.place d (read x))).2.2)) := by
  rw [← h.star,b.block_apply]
  dsimp only
  rw [h.fixed]

end Adapted

end KSVacuum.QuotientVolume.Interval.Anchors
