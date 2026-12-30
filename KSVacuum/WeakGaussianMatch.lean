import KSVacuum.WeakGaussianCoordinates

/-!
# The pointwise spatial and longitudinal decomposition at one fixed twist
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

open Haar.Forest.Rect.TreeChart
open Linear

/-- The unpinned microscopic action splits across spatial modes and the
based gauge difference. The two coordinate equations fix the signs at the seam. -/
def Matches (x σ a : ℝ) (Ω : GroupQ) (F : Coordinates.Space hn (Fin n) → ℝ) : Prop :=
  ∀ (z : Coordinates.Space hn (Fin n)) (y : Fin n → Mesh.Vector N) (u : Fin n → Gauge hn),
    (∀ i, spatial hn z i = Linear.treeMap hn (Y hn r x (y i))) →
    (∀ i v, temporal hn z i v = based hn (u i) v + primitive hn (Y hn r x (y i)) v -
      Twisted.spin Ω i (primitive hn (Y hn r x (y (finRotate n i))) v)) →
    F z = (∑ i, Mesh.action hn r σ 0 (y i) (next (turn hn r Ω) y i)) +
      ∑ i, Hodge.totalMass N (Linear.gradient (based hn (u i))) / (2*a)

end KSVacuum.Weak.Gaussian
