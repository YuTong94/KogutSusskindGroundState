import KSVacuum.WeakSymbolTransport
import KSVacuum.WeakGaussianLabels
import KSVacuum.VarianceSymmetryParityPair
import KSVacuum.VarianceSymmetryCompatibility

/-!
# Testing the actual short circle and its repetitions
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Weak.Gaussian.Cells

open Haar Haar.Forest Haar.Forest.Rect.Mesh
variable {d N M W n m l q T : ℕ} [NeZero N] [NeZero M] [NeZero W]
  [NeZero n] [NeZero m] [NeZero l] [NeZero T]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  {U : Index → P.Residual × ℤ → ℝ}

omit [NeZero N] [NeZero M] [NeZero W] [NeZero n] [NeZero m] [NeZero l] [NeZero T] in
theorem tile_length (f : MeshTiling P Q) (hl : l = q*2) : T = q*W := by
  have a := (repeat_period P.time.periodic q).knot 0
  have b := Q.time.periodic.knot 0
  rw [f.time,hl,mul_comm q] at b
  rw [a] at b
  rw [mul_comm]
  exact_mod_cast (add_left_cancel b).symm

/-- Only the actual short circle and its repeats enter the lower bound. -/
theorem tiling_tests (f : MeshTiling P Q) (hl : l = q*2) (hq : 0 < q)
    (w : Window d)
    (r : ∀ (u : ℕ) [NeZero u] (hu : 0 < q*u) (e : l*u = q*u*2),
      Reads (Q.timeRepeat u) w (labels (f.trans (Q.time_tiling u)) e) W hu U) :
    Tests d N M W U := by
  refine ⟨q,hq,?_⟩
  rintro v hv ⟨u,rfl⟩
  let : NeZero u := ⟨by rintro rfl; simp at hv⟩
  have e : l*u = q*u*2 := by rw [hl]; ring
  exact ⟨T*u,n,m,l*u,inferInstance,inferInstance,inferInstance,inferInstance,
    Q.timeRepeat u,w,_,tile_length (f.trans (Q.time_tiling u)) e,r u hv e⟩

end KSVacuum.CircleLog.Probe
