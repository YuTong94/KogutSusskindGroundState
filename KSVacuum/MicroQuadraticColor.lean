import KSVacuum.MicroQuadraticRoot
import KSVacuum.RectFlatColors

/-!
# Complex color components and the oriented two-dimensional curl
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

open Haar.Forest.Rect.Linearized

/-- Quaternion infinitesimals have half the size of physical angles. -/
def shade (a : Fin 3) : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (colour q a : ℂ)
      map_add' := fun p q => by rw [colour_add,Complex.ofReal_add]
      map_smul' := fun t q => by
        rw [← Complex.coe_smul]
        fin_cases a <;> simp [colour] <;> ring }

theorem shade_star (a : Fin 3) (q : ℍ) : shade a (star q) = -shade a q := by
  change (colour (star q) a : ℂ) = -(colour q a : ℂ)
  fin_cases a <;> simp [colour]

theorem shade_one (a : Fin 3) : shade a 1 = 0 := by
  change (colour 1 a : ℂ) = 0
  fin_cases a <;> simp [colour]

theorem shade_square (q : ℍ) (h : q.re = 0) :
    ∑ i, ‖shade i q‖^2 = 4 * ‖q‖^2 := by
  change ∑ i, ‖(colour q i : ℂ)‖^2 = _
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using colour_sq q h

abbrev Plane (N M : ℕ) := SpatialEdge N M → ℂ

def planeCurl (u : Plane N M) (x : SpatialSite N M) :=
  u (x,.x) + u (x + spatialStep .x,.y) - (u (x,.y) + u (x + spatialStep .y,.x))

def curlForce (c : ℝ) (u : Plane N M) (e : SpatialEdge N M) :=
  let W := planeCurl u
  let x := e.1
  c^2 • match e.2 with
    | .x => W x - W (x - spatialStep .y)
    | .y => W (x - spatialStep .x) - W x

def colorField (a : Fin 3) : RealField N M →L[ℝ] Plane N M :=
  ContinuousLinearMap.pi fun e => (shade a).comp (ContinuousLinearMap.proj e)

omit [NeZero N] [NeZero M] in
theorem colorField_at (a : Fin 3) (F : RealField N M) (e : SpatialEdge N M) :
    colorField a F e = shade a (F e) := rfl

end KSVacuum.Physical.MicroEuler
