import KSVacuum.MicroCovarianceStaple
import KSVacuum.MicroTransportPhysical

/-!
# The selected stationary branch commutes with frame changes and translations
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable (R : FrameShift N M)
variable {r s : ℝ} {X Y : State N M}

theorem transform_norm (A : RealField N M) : ‖R.transform A‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro e
  rw [transform_apply,link,rotate_norm]
  exact norm_le_pi_norm ..

theorem path_norm (P : RealPath N M) : ‖post R.transform P‖ ≤ ‖P‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (R.transform_norm (P t)).trans (P.norm_coe_le_norm t)

theorem force_map (m : ℝ) (P W : RealPath N M) :
    realForce (uniform N M m) (post R.transform P) (post R.transform W) =
      post R.transform (realForce (uniform N M m) P W) := by
  apply ContinuousMap.ext
  intro t
  funext e
  simp only [realForce_apply,post_apply,transform_apply,ambient_transform]

variable (h : Tube r s X Y)
include h

theorem near : Near r (actual (R.act X)) (actual (R.act Y)) (uniform N M (s^2)) := by
  refine ⟨h.small,actual_unit _,actual_unit _,?_,h.weight⟩
  rw [← transform_actual,← transform_actual,← map_sub]
  exact (mul_le_mul_of_nonneg_left (R.transform_norm _) (norm_nonneg embedL)).trans_lt h.close

theorem solves :
    Solves (actual (R.act X)) (actual (R.act Y)) (realForce (uniform N M (s^2)))
      (post R.transform (trajectory r (actual X) (actual Y) (uniform N M (s^2))))
      (post R.transform (tangent r (actual X) (actual Y) (uniform N M (s^2)))) := by
  have b := h.toNear.solves
  refine ⟨?_,?_,b.path.map _,?_⟩
  · rw [post_apply,b.first,transform_actual]
  · rw [post_apply,b.last,transform_actual]
  rw [force_map]
  exact b.equation.map _

theorem branch :
    trajectory r (actual (R.act X)) (actual (R.act Y)) (uniform N M (s^2)) =
      post R.transform (trajectory r (actual X) (actual Y) (uniform N M (s^2))) ∧
    tangent r (actual (R.act X)) (actual (R.act Y)) (uniform N M (s^2)) =
      post R.transform (tangent r (actual X) (actual Y) (uniform N M (s^2))) := by
  refine (R.near h).only (R.solves h) ((lift_path_norm _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (R.path_norm _) (norm_nonneg embedL)).trans
    (h.slow.le.trans (by linarith only [h.small.pos]))

theorem tube : Tube r s (R.act X) (R.act Y) := by
  refine ⟨R.near h,h.short,?_⟩
  rw [(R.branch h).2]
  exact (mul_le_mul_of_nonneg_left (R.path_norm _) (norm_nonneg embedL)).trans_lt h.slow

theorem along (a : I) : travel r s (R.act X) (R.act Y) a = R.act (travel r s X Y a) := by
  apply actual_injective
  rw [(R.tube h).position,(R.branch h).1,post_apply,← transform_actual,h.position]

theorem terminal (e : SpatialEdge N M) :
    terminalSpeed r s (R.act X) (R.act Y) e = R.link e (terminalSpeed r s X Y (R.edge e)) := by
  rw [terminalSpeed,(R.branch h).2]
  rfl

end FrameShift

end KSVacuum.Physical.MicroEuler
