import KSVacuum.MicroLocalInduction
import KSVacuum.MicroBarrierRegime

/-!
# Embedding real endpoint tubes into the common inner complex domain
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {S c s : ℝ} {X Y : State N M}

theorem in_box (h : Level k) (t : ‖embedL‖ * ‖actual Y-actual X‖ ≤ k*r/4)
    (v : s^2 ≤ k*r^2) : Box r k (stateData X Y s) := by
  have b : ‖actual X‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun e => (actual_unit X e).le
  constructor
  · exact (lift_norm (actual X)).trans ((mul_le_of_le_one_right (norm_nonneg embedL) b).trans
      (le_add_of_nonneg_right h.pos.le))
  · change ‖liftField (actual Y) - liftField (actual X)‖ ≤ _
    rw [← map_sub]
    exact (lift_norm _).trans t
  change ‖weights (uniform N M (s^2))‖ ≤ _
  rw [weights_norm]
  exact (square_weight N M s).trans v

theorem half_level : Level (1/2) := ⟨by norm_num,by norm_num⟩

theorem inner_box (w : Slab r S c) (d : c ≤ r/2) (u : s ∈ Set.Icc 0 c)
    (v : Y ∈ Barrier.balls X S) : Box r (1/2) (stateData X Y s) := by
  apply in_box half_level
  · have a := mul_le_mul_of_nonneg_left (ball_chord v w.radius.le) (norm_nonneg embedL)
    have b := mul_nonneg (norm_nonneg embedL)
      (mul_nonneg magneticConstant_nonneg (sq_nonneg c))
    linarith only [w.room,a,b]
  have e := pow_le_pow_left₀ u.1 (u.2.trans d) 2
  nlinarith only [e,sq_nonneg r]

end KSVacuum.Physical.MicroEuler.Locality
