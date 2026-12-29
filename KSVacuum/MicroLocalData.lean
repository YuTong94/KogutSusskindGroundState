import KSVacuum.MicroLocalSlice
import KSVacuum.CoverKernelMicroOrder

/-!
# The two observed slices as a single complex boundary datum
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}

def pointData (U : Edge N M T → GroupQ) (t : ZMod T) (c : ℝ) :=
  stateData (plane U t) (back U t) c

omit [NeZero T] in
theorem chord_bound (d : δ ≤ S) (h : Curvature U δ) (t : ZMod T) :
    ‖actual (back U t) - actual (plane U t)‖ ≤ S := by
  apply (pi_norm_le_iff_of_nonneg (h.nonneg.trans d)).mpr
  intro e
  change ‖reprQ (back U t e) - reprQ (plane U t e)‖ ≤ S
  rw [← dist_repr,dist_comm,plane,back,point_time,← shift_right _ _
    (U (point e.1 t + step (axis e.2),2)),inv_mul_cancel_right]
  exact (h.face _ _ _).trans d

omit [NeZero T] in
theorem point_box (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S)
    (h : Curvature U δ) (t : ZMod T) : Locality.Box r (1/2) (pointData U t c) := by
  apply Locality.in_box Locality.half_level
  · have a := mul_le_mul_of_nonneg_left (chord_bound e h t) (norm_nonneg embedL)
    have b := mul_nonneg (norm_nonneg embedL)
      (mul_nonneg magneticConstant_nonneg (sq_nonneg c))
    linarith only [w.room,a,b]
  nlinarith only [pow_le_pow_left₀ w.time.le d 2,sq_nonneg r]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
