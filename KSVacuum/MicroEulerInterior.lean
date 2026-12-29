import KSVacuum.MicroEulerSubpath
import KSVacuum.MicroEulerDeviation

/-!
# A short-time domain closed under taking initial segments
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

structure Interior (r : ℝ) (A B : RealField N M) (ν : Charges N M) : Prop
    extends Near r A B ν where
  short : Short r
  slow : ‖embedL‖ * ‖tangent r A B ν‖ < r/4

theorem interior_of_close {X Y : State N M} {s : ℝ}
    (h : Near r (actual X) (actual Y) (uniform N M (s^2))) (u : Short r)
    (b : ‖embedL‖ * (2*‖actual Y - actual X‖ + magneticConstant * s^2) < r/4) :
    Interior r (actual X) (actual Y) (uniform N M (s^2)) := by
  refine ⟨h,u,lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg embedL)) b⟩
  have d := norm_le_norm_sub_add (tangent r (actual X) (actual Y) (uniform N M (s^2)))
    (freeSpeed X Y)
  exact d.trans ((add_le_add h.speed_difference (free_bound_speed X Y)).trans_eq (add_comm _ _))

variable {ν : Charges N M} (h : Interior r A B ν)
include h

theorem Interior.close_along (a : I) : ‖embedL‖*‖trajectory r A B ν a - A‖ < r/4 := by
  have d := h.solves.path.change 0 a a.2.1
  rw [h.solves.first,show ((0:I):ℝ) = 0 from rfl,sub_zero] at d
  exact (mul_le_mul_of_nonneg_left (d.trans
    (mul_le_of_le_one_right (norm_nonneg _) a.2.2)) (norm_nonneg embedL)).trans_lt h.slow

theorem Interior.near_along (a : I) :
    Near r A (trajectory r A B ν a) ((a:ℝ)^2 • ν) := by
  refine ⟨h.small,h.first,h.toNear.sphere h.short a,h.close_along a,?_⟩
  rw [norm_smul_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ a.2.1 a.2.2)).trans_lt h.weight

theorem Interior.along (a : I) :
    Interior r A (trajectory r A B ν a) ((a:ℝ)^2 • ν) := by
  have b := h.near_along a
  refine ⟨b,h.short,?_⟩
  rw [(h.toNear.subpath a b).2]
  exact (mul_le_mul_of_nonneg_left (segment_scaled_bound a _)
    (norm_nonneg embedL)).trans_lt h.slow

end KSVacuum.Physical.MicroEuler
