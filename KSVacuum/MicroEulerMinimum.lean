import KSVacuum.MicroEulerStrict

/-!
# The analytic physical branch uniquely minimizes the rescaled action
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

def cost (r m : ℝ) (A B : RealField N M) :=
  action m (trajectory r A B (uniform N M m)) (extend (tangent r A B (uniform N M m)))

variable {A B : RealField N M} {r m : ℝ} {v : RealPath N M} {z : SpeedField N M}
  (h : Near r A B (uniform N M m)) (u : Short r) (a : 0 ≤ m)

include h u a

theorem Near.small_mass : m ≤ 1/24 := by
  have j := norm_le_pi_norm (uniform N M m) 0
  rw [uniform,Real.norm_eq_abs,abs_of_nonneg a] at j
  linarith only [j,h.weight,u.radial,sq_nonneg (‖projectQ‖*r)]

variable (k : Competitor A B v z)
include k

theorem Near.coercive :
    (∫ t in (0:ℝ)..1, separation (trajectory r A B (uniform N M m)) v t)
      ≤ action m v z - cost r m A B := by
  apply action_comparison (h.competitor u) k h.solves.path h.solves.equation a
    (h.small_mass u a)
  intro t e
  have g := h.solves.field_bound h.first u h.speed
  exact (radial_bound ((ContinuousMap.norm_coe_le_norm _ t).trans g) h.weight.le
    ((ContinuousMap.norm_coe_le_norm _ t).trans h.speed) e).trans u.radial

theorem Near.minimum : cost r m A B ≤ action m v z :=
  sub_nonneg.mp ((separation_integral _ _).trans (h.coercive u a k))

theorem Near.unique (d : action m v z ≤ cost r m A B) :
    v = trajectory r A B (uniform N M m) :=
  separation_strict ((h.coercive u a k).trans (sub_nonpos.mpr d))

end KSVacuum.Physical.MicroEuler
