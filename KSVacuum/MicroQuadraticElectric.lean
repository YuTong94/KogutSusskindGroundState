import KSVacuum.MicroQuadraticTransport

/-!
# Electric velocity and its curl force in the periodic interpolation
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

def electricAccel (X : History T N M) (τ : ZMod T) (c t : ℝ) :=
  fieldSlice (Flow.generator (rectFrame T N M) 1 c (Flow.inside (rectFrame T N M) 1 c t X)) τ

theorem electric_deriv : HasDerivAt (electric X τ c) (electricAccel X τ c t) t := by
  apply hasDerivAt_pi.mpr
  intro e
  let j := (lp.evalCLM ℂ (fun _ : Rect T N M => ℂ) 2 (τ,e.1)).restrictScalars ℝ
  have y := hasDerivAt_pi.mp (Flow.inside_deriv (rectFrame T N M) 1 c X t) (axis e.2)
  have d := j.hasFDerivAt.comp_hasDerivAt t y
  exact d

theorem grad_back (V : Signal (Rect T N M) 2) (x y : SpatialSite N M) :
    grad 1 (-(0,y) : Rect T N M) V (τ,x) = V (τ,x-y) - V (τ,x) := by
  rw [grad,Nat.cast_one,one_smul]
  change V (τ + -0,x + -y) - V (τ,x) = _
  rw [neg_zero,add_zero,← sub_eq_add_neg]

theorem electric_force (e : SpatialEdge N M) :
    electricAccel X τ c t e = curlForce c (corrected X τ c t) e := by
  rcases e with ⟨x,i⟩
  let Y := Flow.inside (rectFrame T N M) 1 c t X
  change Flow.generator (rectFrame T N M) 1 c Y (axis i) (τ,x) = _
  cases i
  · rw [axis_x,Flow.generator_x,frame_y]
    change (-((c^2:ℝ):ℂ)) • grad 1 (-(0,spatialStep .y) : Rect T N M) (Y 2) (τ,x) = _
    rw [grad_back,neg_smul,← smul_neg,neg_sub]
    simp only [curlForce,corrected_curl,← Complex.coe_smul]
    rfl
  rw [axis_y,Flow.generator_y,frame_x]
  change ((c^2:ℝ):ℂ) • grad 1 (-(0,spatialStep .x) : Rect T N M) (Y 2) (τ,x) = _
  rw [grad_back]
  simp only [curlForce,corrected_curl,← Complex.coe_smul]
  rfl

end KSVacuum.Physical.MicroEuler
