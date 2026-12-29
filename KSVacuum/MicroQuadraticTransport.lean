import KSVacuum.MicroQuadraticFrame

/-!
# Redistribution of each temporal link to constant density on its time interval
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

omit [NeZero N] [NeZero M] [NeZero T]
variable (X : History T N M) (τ : ZMod T) (c t : ℝ)

def temporalGradient (X : History T N M) (τ : ZMod T) : Plane N M :=
  fun e => X 2 (τ,e.1 + spatialStep e.2) - X 2 (τ,e.1)

def transportedEnd (X : History T N M) (τ : ZMod T) : Plane N M :=
  fieldSlice X (τ+1) - temporalGradient X τ

/-- Undo the constant temporal density along the interpolating path. -/
def corrected (X : History T N M) (τ : ZMod T) (c t : ℝ) : Plane N M :=
  fieldSlice (Flow.trajectory (rectFrame T N M) 1 c t X) τ - t • temporalGradient X τ

def electric (X : History T N M) (τ : ZMod T) (c t : ℝ) :=
  fieldSlice (Flow.inside (rectFrame T N M) 1 c t X) τ

theorem corrected_zero : corrected X τ c 0 = fieldSlice X τ := by
  rw [corrected,Flow.trajectory_start,zero_smul,sub_zero]

theorem corrected_deriv : HasDerivAt (corrected X τ c) (electric X τ c t) t := by
  apply hasDerivAt_pi.mpr
  intro e
  let j := (lp.evalCLM ℂ (fun _ : Rect T N M => ℂ) 2 (τ,e.1)).restrictScalars ℝ
  have m := j.hasFDerivAt.comp_hasDerivAt t
    (Flow.trajectory_deriv (rectFrame T N M) 1 c t X (axis e.2) (axis_space e.2))
  have b := m.sub ((hasDerivAt_id' t).smul_const (temporalGradient X τ e))
  apply b.congr_deriv
  rw [map_add,one_smul]
  change electric X τ c t e + grad 1
    (Flow.direction (rectFrame T N M) (axis e.2)) (X 2) (τ,e.1) - temporalGradient X τ e = _
  rw [frame_grad]
  exact add_sub_cancel_right ..

theorem corrected_curl (x : SpatialSite N M) :
    planeCurl (corrected X τ c t) x = Flow.inside (rectFrame T N M) 1 c t X 2 (τ,x) := by
  have j (Y : Plane N M) :
      planeCurl (Y - t • temporalGradient X τ) x = planeCurl Y x := by
    simp only [planeCurl,Pi.sub_apply,Pi.smul_apply,temporalGradient,smul_sub,
      add_right_comm x (spatialStep .x) (spatialStep .y)]
    abel
  rw [corrected,j,← frame_curl,Flow.trajectory_curl]

end KSVacuum.Physical.MicroEuler
