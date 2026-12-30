import KSVacuum.WeakGaussianMorph

/-!
# Transport of free inputs by one pair of parent layers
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

def pairShift (n m l : ℕ) (s : ℤ) : Vert n m l := (0,0,↑(s*2))

omit [NeZero N] [NeZero M] [NeZero T] [NeZero W] [NeZero n] [NeZero m] [NeZero l] in
theorem shift_zero (s : ℤ) : h.parent.vertex (pairShift n m l s) = 0 := by
  refine Prod.ext (map_zero (ZMod.castHom h.parent.east (ZMod n)))
    (Prod.ext (map_zero (ZMod.castHom h.parent.north (ZMod m))) ?_)
  change ZMod.castHom h.parent.time (ZMod 2) (↑(s*2)) = 0
  rw [map_intCast,Int.cast_mul,Int.cast_ofNat,show (2:ZMod 2) = 0 by decide,mul_zero]

omit [NeZero N] [NeZero M] [NeZero T] [NeZero W] [NeZero n] [NeZero m] in
include straight in
theorem shift_value (e : W = 2*d) (s : ℤ) :
    h.shift (pairShift n m l s) = (0,0,↑(s*(W:ℤ))) := by
  refine Prod.ext (sub_self (Q.east.base 0)) (Prod.ext (sub_self (Q.north.base 0)) ?_)
  change Q.time.base (↑(s*2)) - Q.time.base 0 = ↑(s*W)
  have b : Q.time.base 0 = 0 := by
    simpa only [Int.cast_zero,straight,zero_mul] using Q.time.base_cast 0
  rw [b,sub_zero,Q.time.base_cast,straight]
  congr 1
  rw [e,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

omit [NeZero N] [NeZero M] [NeZero T] [NeZero W] [NeZero n] [NeZero m] in
include straight in
theorem shift_link (e : W = 2*d) (s : ℤ) (p : Index) :
    ((linkAt N M T p).1 + h.shift (pairShift n m l s),(linkAt N M T p).2) =
      linkAt N M T (Energy.offset (s*W,0,0) p) := by
  rw [shift_value h straight e]
  simp [linkAt,Energy.offset,TreeChart.project,Energy.Flow.origin]

include straight in
theorem velocity_shift (e : W = 2*d) (s : ℤ) (Y : Q.Residual → Color) (p : Index) :
    Linearized.velocity Q w (Y ∘ h.deckResidual _ (shift_zero h s)) (linkAt N M T p) =
      Linearized.velocity Q w Y (linkAt N M T (Energy.offset (s*W,0,0) p)) := by
  rw [← shift_link h straight e]
  exact velocity_morph w (h.deckMorph _ (shift_zero h s)) Y _

end Cells

end KSVacuum.Weak.Gaussian
