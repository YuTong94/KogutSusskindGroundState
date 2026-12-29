import KSVacuum.RectHessianCoordinates
import KSVacuum.VarianceSymmetryParityContinuous
import KSVacuum.RectHessianCore

/-!
# The actual reconstructed child as a function of scalar coordinates and internal gauges
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)

def field (B : Edge n m l → GroupQ) (z : (P.Scalar → ℝ) × (P.Internal → GroupQ)) :=
  P.fiber z.2 w.star P.pivot P.origin (B,P.bundle z.1)

end KSVacuum.Haar.Forest.Rect.Mesh.Band
