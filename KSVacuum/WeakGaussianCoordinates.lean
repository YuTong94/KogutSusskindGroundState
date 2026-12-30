import KSVacuum.WeakGaussianChain
import KSVacuum.ResidualMap
import KSVacuum.WeakMaxwellSeam

/-!
# Microscopic transverse modes and independent based temporal coordinates
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)


/-- A based temporal field has one real triple at each vertex other than
the spatial root. -/
abbrev Gauge (hn : 0 < N) := Coordinates.Time hn × Fin 3 → ℝ

def vertex (v : Gauge hn) (i : Coordinates.Time hn) : ℍ :=
  ⟨0,v (i,0),v (i,1),v (i,2)⟩

def based (v : Gauge hn) : Frame :=
  fun w => if h : index hn w = origin hn then 0 else vertex hn v ⟨index hn w,h⟩

def Y (x : ℝ) (v : Mesh.Vector N) : Links :=
  Oscillator.field hn (√x • Mesh.expand (basis hn r 0) v)

theorem based_zero (v : Gauge hn) : based hn v 0 = 0 := by
  change based hn v (liftSite (origin hn)) = 0
  rw [based,index_lift,dite_eq_left rfl]

theorem based_periodic (v : Gauge hn) : Periodic N (based hn v) := by
  intro w i
  rw [based,based,index_periodic hn w i]

theorem based_skew (v : Gauge hn) (i : Site) : (based hn v i).re = 0 := by
  unfold based
  split <;> rfl

theorem Y_skew (x : ℝ) (v : Mesh.Vector N) : Angular (Y hn r x v) :=
  field_angular hn _

theorem Y_periodic (x : ℝ) (v : Mesh.Vector N) : Periodic N (Y hn r x v) :=
  field_periodic hn _

theorem Y_orthogonal (x : ℝ) (v : Mesh.Vector N) : Hodge.Orthogonal N (Y hn r x v) :=
  field_orthogonal hn _

end KSVacuum.Weak.Gaussian
