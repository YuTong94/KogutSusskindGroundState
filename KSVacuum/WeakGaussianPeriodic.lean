import KSVacuum.WeakGaussianShiftLabel
import KSVacuum.WeakGaussianReadLift
import KSVacuum.WeakGaussianConcrete

/-!
# The concrete chart on every finite multiple of the reference period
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

variable (u : 8 < q) (e : W = 2*d) {T' l' q' : ℕ} [NeZero T'] [NeZero l']
  {R : Mesh d N M T' n m l'} (g : MeshTiling P R) (k : MeshTiling Q R)
  (hl' : l' = q'*2) (hq' : 0 < q') (s' : ∀ i, R.time.axis.t i = i*d)

include u k straight s' e in
theorem periodic (z : Space P.Residual q' × Fin 3 → ℝ) (j : Fin q') (a : Fin 3)
    (p : Index) :
    field (unwound h hl hq w) (continuation hq' 1 z) j.val a p =
      lifted (Linearized.velocity R w (fun i b => z (labels g hl' i,b))) a
        (Energy.offset ((j.val:ℤ)*W,0,0) p) := by
  let Y : R.Residual → Color := fun i b => z (labels g hl' i,b)
  have f := read_lift h hl hq straight w g k s' u (continuation hq' 1 z) j.val a p
    (Y ∘ g.deckResidual _ (shift_zero g j.val)) (by
      intro i t _ b
      rw [trivial_continuation,Function.comp_apply]
      unfold Y
      rw [shifted_label g hl' hq' _ _ t b])
  refine f.trans ?_
  change (Linearized.colour (Linearized.velocity R w _ (linkAt N M T' p)) a:ℂ) = _
  rw [velocity_shift g s' w e]
  rfl

end Cells

end KSVacuum.Weak.Gaussian
