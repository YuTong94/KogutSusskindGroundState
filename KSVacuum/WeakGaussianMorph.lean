import KSVacuum.WeakGaussianWindow
import KSVacuum.VarianceSymmetryField
import KSVacuum.CoverKernelDeckMorph

/-!
# Functoriality of the linearized free variation on periodic meshes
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

variable {T' l' : ℕ} [NeZero T'] [NeZero l'] {R : Mesh d N M T' n m l'}
  (g : MeshTiling P R) (k : MeshTiling Q R)

omit [NeZero W] in
theorem velocity_morph (F : MeshMorph Q R) (Y : Q.Residual → Color) (e : Edge N M T') :
    Linearized.velocity R w (Y ∘ F.residual) e =
      Linearized.velocity Q w Y (F.bottom e) := by
  unfold Linearized.velocity
  apply congrArg (fun f : ℝ → ℍ => deriv f 0)
  funext t
  exact congrArg reprQ (congrFun (F.field 1 (t • Y) w) e)

omit [NeZero W] in
theorem velocity_repeat (Y : Q.Residual → Color) (p : Index) :
    Linearized.velocity R w (Y ∘ k.residual) (linkAt N M T' p) =
      Linearized.velocity Q w Y (linkAt N M T p) := by
  have e := velocity_morph w k.morph Y (linkAt N M T' p)
  change Linearized.velocity R w (Y ∘ k.residual) (linkAt N M T' p) =
      Linearized.velocity Q w Y (k.child.edge (linkAt N M T' p)) at e
  rwa [k.child.edge_linkAt] at e

omit [NeZero W] [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero T]
  [NeZero T'] [NeZero l] [NeZero l'] in
theorem cast_join {a b c : ℕ} (p : a ∣ b) (q : b ∣ c) (v : a ∣ c) (x : ZMod c) :
    ZMod.castHom p (ZMod a) (ZMod.castHom q (ZMod b) x) = ZMod.castHom v (ZMod a) x := by
  have f : Function.Surjective (fun t : ℤ => (t:ZMod c)) := ZMod.intCast_surjective
  obtain ⟨t,rfl⟩ := f x
  simp only [map_intCast]

theorem residual_join (i : R.Residual) :
    h.residual (k.residual i) = g.residual i := by
  apply Subtype.ext
  apply Subtype.ext
  change h.child.edge (k.child.edge i.val.val) = g.child.edge i.val.val
  simp only [ParentTiling.edge,ParentTiling.vertex,cast_join _ _ g.child.east,
    cast_join _ _ g.child.north,cast_join _ _ g.child.time]

end Cells

end KSVacuum.Weak.Gaussian
