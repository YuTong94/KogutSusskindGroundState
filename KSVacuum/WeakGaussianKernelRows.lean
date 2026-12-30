import KSVacuum.WeakGaussianCoefficients
import KSVacuum.RectBlockDifferential

/-!
# The three finite equations for the free tangent field
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells

open Linearized
variable {d n m l N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh d N M T n m l) (w : Window d)

open Filter Topology
variable (Y : P.Residual → Color)

theorem velocity_tree (r : P.Internal) :
    Linearized.velocity P w Y (P.link r.val) = 0 := by
  refine ((curve_tangent P w Y).rate _).unique ?_
  have h : P.routing.used (P.link r.val) := ⟨r,rfl⟩
  simpa only [Linearized.curve,P.fields_tree w _ h] using
    (hasDerivAt_const (0:ℝ) (reprQ 1))

theorem velocity_free (i : P.Residual) :
    Linearized.velocity P w Y i.val.val = embed (Y i) := by
  have p := P.fields_free w (B:=1) (y:=0) i
  rw [P.fields_one] at p
  have a : P.origin 1 i = 1 := by simpa using p.symm
  apply ((curve_tangent P w Y).rate _).unique
  have b := (exponential_tangent (fun _ : Edge N M T => Y i)).rate i.val.val
  simp only [Linearized.curve,P.fields_free w,a,mul_one,Pi.smul_apply]
  exact b

theorem velocity_read :
    Linearized.read P (Linearized.velocity P w Y) = 0 := by
  funext e
  apply ((block_tangent (curve_tangent P w Y) P).rate e).unique
  refine (hasDerivAt_const (0:ℝ) (reprQ 1)).congr_of_eventuallyEq ?_
  filter_upwards [curve_block P w Y] with t ht
  rw [ht]
  rfl

end Cells

end KSVacuum.Weak.Gaussian
