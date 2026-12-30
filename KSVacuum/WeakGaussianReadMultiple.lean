import KSVacuum.WeakGaussianWinding

/-!
# Agreement of the infinite stencil on all longer winding covers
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

open TreeChart.Twisted

omit [NeZero N] [NeZero M] [NeZero T] [NeZero T'] [NeZero n] [NeZero m]
  [NeZero l] [NeZero W] in
include k u hl hl' in
theorem multiple_large : 8 < q' := by
  have b := Nat.le_of_dvd (NeZero.pos l') k.parent.time
  omega

include u k straight s' e in
theorem multiple_component (y : P.Residual → ℤ → Color) (s : ℤ) (a : Fin 3) :
    component (chartLift g hl' hq' w y) a ∘ Energy.offset (s*W,0,0) =
      field (unwound h hl hq w) y s a := by
  have u' := multiple_large hl u k hl'
  funext p
  have b : Energy.offset (s*W,0,0) p =
      Energy.offset (Energy.stride W N M (s,0,0)) p := by simp [Energy.stride]
  rw [Function.comp_apply,Twisted.component,b,chart_stride g hl' hq' s' w u' _ e]
  refine (read_lift h hl hq straight w g k s' u y s a p
    (localInput g hl' hq' (translate y s) 0 p) ?_).symm
  intro i t c f
  rw [localInput,f,position_residue hl' hq',close_time hq' u' c,zero_add]
  rfl

end Cells

end KSVacuum.Weak.Gaussian
