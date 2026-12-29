import KSVacuum.MicroQuadraticColor
import KSVacuum.RegularUpperSlice
import KSVacuum.EllipticCoverEnergyFlowEndpoints

/-!
# Evaluation of the periodic slab generator on a physical time plane
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

open Uneven.Slab.Elliptic.Exhaustion.Energy
open Haar.Forest.Rect.Mesh.MicroSlice
open scoped ENNReal

variable {T : ℕ} [NeZero T] {c : ℝ}

abbrev History (T N M : ℕ) := VectorField (Rect T N M) 2

section
omit [NeZero N] [NeZero M] [NeZero T]
variable (τ : ZMod T) (x : SpatialSite N M) (i : Axis)

theorem frame_x : (rectFrame T N M).x = (0,spatialStep .x) := by
  change (((0:ℤ):ZMod T),((1:ℤ):ZMod N),((0:ℤ):ZMod M)) = _
  simp [spatialStep]

theorem frame_y : (rectFrame T N M).y = (0,spatialStep .y) := by
  change (((0:ℤ):ZMod T),((0:ℤ):ZMod N),((1:ℤ):ZMod M)) = _
  simp [spatialStep]

theorem frame_time : (rectFrame T N M).time = (1,0,0) := by
  change (((1:ℤ):ZMod T),((0:ℤ):ZMod N),((0:ℤ):ZMod M)) = _
  simp

theorem axis_x : axis .x = 0 := rfl
theorem axis_y : axis .y = 1 := rfl

theorem axis_space : axis i ≠ 2 := by cases i <;> decide

theorem frame_dir : Flow.direction (rectFrame T N M) (axis i) = (0,spatialStep i) := by
  cases i
  · exact frame_x
  exact frame_y

theorem frame_grad (X : Signal (Rect T N M) 2) :
    grad 1 (Flow.direction (rectFrame T N M) (axis i)) X (τ,x) =
      X (τ,x + spatialStep i) - X (τ,x) := by
  rw [grad,frame_dir,Nat.cast_one,one_smul]
  change X (τ+0,x + spatialStep i) - X (τ,x) = _
  rw [add_zero]

def fieldSlice (X : History T N M) (τ : ZMod T) : Plane N M :=
  fun e => X (axis e.2) (τ,e.1)

theorem frame_curl (X : History T N M) :
    Uneven.Slab.Elliptic.Exhaustion.Energy.magnetic (rectFrame T N M) 1 X (τ,x) = planeCurl (fieldSlice X τ) x := by
  change grad 1 (Flow.direction (rectFrame T N M) (axis .x)) (X 1) (τ,x) -
    grad 1 (Flow.direction (rectFrame T N M) (axis .y)) (X 0) (τ,x) = _
  rw [frame_grad,frame_grad]
  simp only [planeCurl,fieldSlice,axis_x,axis_y]
  abel
end

end KSVacuum.Physical.MicroEuler
