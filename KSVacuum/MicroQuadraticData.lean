import KSVacuum.MicroQuadraticBalance
import KSVacuum.MicroQuadraticTransport
import KSVacuum.RectBlockPeriod

/-!
# Differentials of the two gauge-transported endpoints on a spacetime history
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

open Haar.Forest.Rect Haar.Forest.Rect.Linearized
open Uneven.Slab.Elliptic.PeriodicGrid.Forms

variable {U : ℝ → Haar.Forest.Rect.Edge N M T → GroupQ} {A : Haar.Forest.Rect.Edge N M T → ℍ} (τ : ZMod T)

def firstAngle (A : Haar.Forest.Rect.Edge N M T → ℍ) (τ : ZMod T) : RealField N M :=
  fun e => A (Mesh.MicroSlice.point e.1 τ,axis e.2)

def lastAngle (A : Haar.Forest.Rect.Edge N M T → ℍ) (τ : ZMod T) : RealField N M :=
  fun e => A (Mesh.MicroSlice.point e.1 τ,2) + A (Mesh.MicroSlice.point e.1 (τ+1),axis e.2) +
    -A (Mesh.MicroSlice.point e.1 τ + step (axis e.2),2)

omit [NeZero T] [NeZero M] [NeZero N] in
theorem first_curve (h : Tangent U A) :
    EndpointCurve (fun t => actual (plane (U t) τ)) (firstAngle A τ) where
  start := by funext e; simp [actual,plane,h.at_zero]
  speed := hasDerivAt_pi.mpr fun e => h.rate (Mesh.MicroSlice.point e.1 τ,axis e.2)
  unit _ := actual_unit _

omit [NeZero T] [NeZero M] [NeZero N] in
theorem last_curve (h : Tangent U A) :
    EndpointCurve (fun t => actual (back (U t) τ)) (lastAngle A τ) where
  start := by funext e; simp [actual,back,h.at_zero]
  speed := by
    have d (e : Haar.Forest.Rect.Edge N M T) : TreeChart.Rate (fun t => U t e) (A e) :=
      ⟨by rw [h.at_zero]; rfl,h.rate e⟩
    exact hasDerivAt_pi.mpr fun e =>
      (((d (Mesh.MicroSlice.point e.1 τ,2)).mul (d (Mesh.MicroSlice.point e.1 (τ+1),axis e.2))).mul
        (d (Mesh.MicroSlice.point e.1 τ + step (axis e.2),2)).inv).deriv
  unit _ := actual_unit _

theorem physical_output (A : Haar.Forest.Rect.Edge N M T → ℍ) (a i : Fin 3) (x : SpatialSite N M) :
    output (data A a) i (τ,x) = shade a (A (Mesh.MicroSlice.point x τ,i)) := by
  change shade a (A ((x.1,x.2,ZMod.finEquiv T ((ZMod.finEquiv T).symm τ)),i)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem fieldSlice_first (A : Haar.Forest.Rect.Edge N M T → ℍ) (a : Fin 3) :
    fieldSlice (output (data A a)) τ = colorField a (firstAngle A τ) := by
  funext e
  exact physical_output τ A a (axis e.2) e.1

theorem fieldSlice_last (A : Haar.Forest.Rect.Edge N M T → ℍ) (a : Fin 3) :
    transportedEnd (output (data A a)) τ = colorField a (lastAngle A τ) := by
  funext e
  simp only [transportedEnd,fieldSlice,temporalGradient,Pi.sub_apply,physical_output,
    colorField_at,lastAngle,point_space,map_add,map_neg]
  abel

end KSVacuum.Physical.MicroEuler
