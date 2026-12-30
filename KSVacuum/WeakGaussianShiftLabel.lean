import KSVacuum.WeakGaussianDeck
import KSVacuum.WeakGaussianContinue

/-!
# The winding number of a translated free coordinate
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

theorem shifted_label (s : ℤ) (i : Q.Residual) (t : ℤ)
    (b : (Q.address i).2.2 = ↑t) :
    labels h hl (h.deckResidual _ (shift_zero h s) i) = (h.residual i,residue hq (s+t/2)) := by
  rw [labels_apply,h.deck_residual,h.deck_address,Prod.snd_add,Prod.snd_add,b]
  change (_,position hl ((t:ZMod l) + ↑(s*2))) = _
  rw [← Int.cast_add,position_residue hl hq,Int.add_mul_ediv_right _ _
    (by decide : (2:ℤ) ≠ 0),add_comm _ s]

omit [NeZero W] [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] in
theorem trivial_continuation {I : Type} (z : Space I q × Fin 3 → ℝ) (i : I) (t : ℤ) :
    continuation hq 1 z i t = fun a => z ((i,residue hq t),a) := by
  rw [continuation,one_zpow]
  exact Matrix.one_mulVec _

end Cells

end KSVacuum.Weak.Gaussian
