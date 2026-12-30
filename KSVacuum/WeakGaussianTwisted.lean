import KSVacuum.WeakGaussianUnique
import KSVacuum.WeakGaussianReadMultiple
import KSVacuum.WeakGaussianCharge

/-!
# Physical Hessian image identity for the free variables on a twisted ring
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog TreeChart TreeChart.Twisted QuotientVolume Torus
open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
variable {d n l q N T W : ℕ}
  [NeZero N] [NeZero W] [NeZero T] [NeZero n] [NeZero l] [NeZero d]
  {P : Mesh d N N W n n 2} {Q : Mesh d N N T n n l}
  (h : MeshTiling P Q) (hl : l = q*2) (hq : 0 < q)
  (straight : ∀ i, Q.time.axis.t i = i*d)
  (w : Window d) (u : 8 < q) (e : W = 2*d)
  {l' q' : ℕ} [NeZero l'] {R : Mesh d N N (l'*d) n n l'}
  (g : MeshTiling P R) (k : MeshTiling Q R)
  (hl' : l' = q'*2) (hq' : 0 < q') (s' : ∀ i, R.time.axis.t i = i*d)
  (aligned : Torus.Aligned R) (Ω : GroupQ)
  {K : Type} [Fintype K] (label : K ≃ Aligned.FreeSlots R)
  (z : K → ℝ) (y : Space P.Residual q' × Fin 3 → ℝ)
  (indices : ∀ i a, z (label.symm (i,a)) = y (labels g hl' i,a))
  {t X Y : ℕ} {r f : Uneven.AxisMap t} {c B β : ℝ}

include straight u e k s' indices

/-- The temporal stencil constructed on one short reference circle gives the
exact quadratic response on every tiled circle, at the prescribed seam. -/
theorem twisted_energy (p : r.Repeats N X) (v : f.Repeats N Y)
    (grid : CompleteGrid r f c B β) (hc : 0 < c) (D : Responses r f c) :
    circleCost D Ω ((aligned.physical Ω label).U d (NeZero.pos d) z) =
      ∑ j : Fin q', ∑ x : Vert N N W, ∑ a,
        D.value (root x) (field (unwound h hl hq w)
          (continuation hq' (rotation Ω) y) j.val a) := by
  have u' := multiple_large hl u k hl'
  have f' : l'*d = q'*W := by rw [hl',e,mul_assoc]
  rw [circleCost,physical_field g hl' hq' s' w u' e aligned Ω label z y indices]
  unfold Twisted.total Twisted.bill
  rw [candidate_unfold g hl' hq' s' w u' e,charge_chunks hq' f' p v grid hc D]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
    congrArg (D.value (root x)) (multiple_component h hl hq straight w u e g k hl' hq' s'
      (continuation hq' (rotation Ω) y) j.val a)

end Cells

end KSVacuum.Weak.Gaussian
