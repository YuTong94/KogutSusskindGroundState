import KSVacuum.SlabCurlBound
import KSVacuum.BracketEstimate

/-!
# Spatial weights for all three saddle variables
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)

structure Weighting (N m : ℕ) [NeZero N] [NeZero m] where
  point : Weight (Nodes N)
  field : Weight (Fields N)
  scalar : Weight (Nodes m)
  link : Weight (Fields m)

namespace Weighting

def flip (w : Weighting N m) : Weighting N m :=
  ⟨w.point.flip,w.field.flip,w.scalar.flip,w.link.flip⟩

def up (w : Weighting N m) (x : System N m) : System N m :=
  (w.field.up x.1,w.link.up x.2.1,w.scalar.up x.2.2)

def down (w : Weighting N m) (x : System N m) : System N m :=
  (w.field.down x.1,w.link.down x.2.1,w.scalar.down x.2.2)

theorem cancel (w : Weighting N m) (x : System N m) : w.down (w.up x) = x := by
  simp [down,up,Weight.down_up]

theorem move (w : Weighting N m) (x y : System N m) : bracket (w.up x) y = bracket x (w.up y) := by
  simp only [bracket,up,Weight.move]

structure Slow (w : Weighting N m) (g f : AxisMap k) (ε : ℝ) : Prop where
  aligned : Aligned w.point w.field
  gradient : ∀ D : ℂ, Both w.point w.field (G k D N) ε
  average : Both w.point w.scalar (M g f N m) ε
  block : Both w.field w.link (L g f N m) ε

variable {w : Weighting N m}

theorem Slow.flip (r : w.Slow g f ε) : w.flip.Slow g f ε :=
  ⟨r.aligned.flip, fun D => (r.gradient D).flip,r.average.flip,r.block.flip⟩

theorem Slow.penalty (r : w.Slow g f ε) (he : 0 ≤ ε) (x : System N m) :
    ‖w.point.up (residual g f D (w.field.down x.1) (w.scalar.down x.2.2)) -
      residual g f D x.1 x.2.2‖ ≤ ε * size k D c t x := by
  rw [residual, residual, map_sub, sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (((r.gradient D).adj he).1 x.1) ((r.average.adj he).1 x.2.2)).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ he
  unfold size
  linarith only [(W_lo (k := k) (D := D) (c := c) (t := t) x.1).1,norm_nonneg x.2.1]

end Weighting

end KSVacuum.Uneven.Slab
