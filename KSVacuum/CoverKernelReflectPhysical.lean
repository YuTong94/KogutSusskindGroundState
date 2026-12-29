import KSVacuum.CoverKernelReflectRotation
import KSVacuum.MicroHeatDyadicBound

/-!
# The physical magnetic step is the transfer kernel with half boundary weights
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M : ℕ} [NeZero N] [NeZero M] {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
  (h : a*s ≤ 1)

def spaceFace : Crossing := spatialCross (div_nonneg (mul_nonneg zero_le_two hs.le) ha.le)
def timeFace : Crossing := temporalCross (mul_pos ha hs) h

omit [NeZero N] [NeZero M] in
theorem elbow_norm (U : Layer N M) (x : SpatialSite N M) :
    dist (elbow U x .x .y) (elbow U x .y .x)^2 = spatialSquare (reprQ ∘ U) x := by
  simp only [dist_repr,elbow,spatialSquare,Function.comp_apply,map_mul]

theorem physical_sheet (U : Layer N M) :
    sheetWeight (spaceFace ha hs) U = exp (-(s/a)*spatialPotential U) := by
  change (∏ x, exp (-(2*s/a) * dist (elbow U x .x .y) (elbow U x .y .x)^2)) = _
  simp_rw [elbow_norm]
  rw [← exp_sum,← mul_sum,spatialPotential,ambientPotential]
  congr 1
  ring

theorem physical_boundary (U : Layer N M) :
    boundary (spaceFace ha hs) U = exp (-(s/(2*a))*spatialPotential U) := by
  apply (sq_eq_sq₀ (show 0 ≤ boundary (spaceFace ha hs) U from sqrt_nonneg _)
    (exp_pos _).le).mp
  rw [boundary_sq,physical_sheet,sq,← exp_add]
  congr 1
  ring

theorem physical_wall (U V : Layer N M) :
    crossWeight (walls (timeFace ha hs h) (timeFace ha hs h)) U V =
      freeDensity (a*s) U V := by
  apply prod_congr rfl
  rintro ⟨x,i⟩ _
  cases i <;> rfl

theorem physical_bare :
    bareStep (N := N) (M := M) (spaceFace ha hs)
      (walls (timeFace ha hs h) (timeFace ha hs h)) = magneticStep a s spatialPotential := by
  funext U V
  rw [bareStep,physical_boundary,physical_boundary,physical_wall,magneticStep]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
