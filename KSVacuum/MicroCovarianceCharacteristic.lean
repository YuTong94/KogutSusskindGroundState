import KSVacuum.MicroCovarianceAngular

/-!
# Covariance under the regularized and ordinary characteristic integrals
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable {R : FrameShift N M} {X Y : State N M} {s r : ℝ}
  {f g : Source N M} (q : R.Covariant r f g)
include q

theorem Covariant.track_value (h : Tube r s X Y) (t : I) :
    f (track r (stateData X Y s) t) = g (track r (stateData (R.act X) (R.act Y) s) t) := by
  rw [h.data_track,(R.tube h).data_track,R.along h]
  exact q (h.travel_interior t)

variable (a : RealSource r f) (b : RealSource r g)
include a b

theorem Covariant.regularized_value (h : Tube r s X Y) (t : I) (p : 0 < (t:ℝ)) :
    regularized r f (stateData X Y s) t = regularized r g (stateData (R.act X) (R.act Y) s) t := by
  apply smul_right_injective ℂ p.ne'
  have k := R.tube h
  dsimp only
  rw [regularized_identity (x := stateData X Y s) h.small h.toNear.domain (a.along h),
    regularized_identity (x := stateData (R.act X) (R.act Y) s) k.small k.toNear.domain (b.along k),
    ← track_start (x := stateData X Y s) h.small h.toNear.domain,
    ← track_start (x := stateData (R.act X) (R.act Y) s) k.small k.toNear.domain,
    q.track_value h t,q.track_value h 0]

theorem Covariant.initial :
    R.Covariant r (initialCoeff r f) (initialCoeff r g) := by
  intro s X Y h
  change (∫ t in (0:ℝ)..1, extend (regularized r f (stateData X Y s)) t) =
    ∫ t in (0:ℝ)..1, extend (regularized r g (stateData (R.act X) (R.act Y) s)) t
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  let v : I := ⟨t,ht.1.le,ht.2.le⟩
  change extend _ (v:ℝ) = extend _ (v:ℝ)
  rw [extend_val,extend_val]
  exact q.regularized_value a b h v ht.1

theorem Covariant.next (j : ℕ) :
    R.Covariant r (nextCoeff r j f) (nextCoeff r j g) := by
  intro s X Y h
  have e : transported r f (stateData X Y s) =
      transported r g (stateData (R.act X) (R.act Y) s) := by
    apply ContinuousMap.ext
    intro t
    rw [transported_apply (a.along h),transported_apply (b.along (R.tube h)),q.track_value h]
  rw [nextCoeff,nextCoeff,e]

end FrameShift

end KSVacuum.Physical.MicroEuler
