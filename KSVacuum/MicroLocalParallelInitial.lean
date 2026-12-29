import KSVacuum.MicroLocalTwoPeriods
import KSVacuum.MicroLocalRepeat
import KSVacuum.MicroLocalInitial

/-!
# Comparison of the regularized zeroth-order transport along repeated characteristics
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}
variable {u w : ℝ} (b : Room r k z u w p)
  (d : Parallel h j r w (faster p) a C f F)
include b d

theorem Parallel.along (v : Box r k x) (t : I) :
    ‖alongD r f x t - alongD r F (repeatInput h x) t‖ ≤
      2*C/spanRadius r z u 2*p^j := by
  have v' := repeat_box h v
  have w₁ {c : ℂ} (hc : ‖c‖ ≤ spanRadius r z u 2) :=
    ((b.fit v t).line b.small b.two zero_lt_two (v.track_velocity b.inner b.small t) hc).mono
      b.small b.three.le
  have w₂ {c : ℂ} (hc : ‖c‖ ≤ spanRadius r z u 2) :=
    ((b.fit v' t).line b.small b.two zero_lt_two (v'.track_velocity b.inner b.small t) hc).mono
      b.small b.three.le
  rw [alongD_apply (b.source d.base v),alongD_apply (b.source d.cover v'),div_mul_eq_mul_div]
  refine two_periods (spanRadius_pos b.small b.two zero_lt_two)
    (fun _ a => d.base.smooth (w₁ a)) (fun _ a => d.cover.smooth (w₂ a)) ?_
  intro c hc
  have e := v.admissible b.inner b.small
  rw [track_repeat h b.small e,speed_repeat h b.small e,← repeat_line]
  have q : faster p ≤ p := by nlinarith [b.rate.shrink,b.rate.faster_level.pos,b.rate.top,b.rate.pos]
  exact (d.change (w₁ hc)).trans (mul_le_mul (by linarith [d.base.nonneg])
    (pow_le_pow_left₀ b.rate.faster_level.pos.le q j)
    (pow_nonneg b.rate.faster_level.pos.le _) (by linarith [d.base.nonneg]))

theorem Parallel.initial :
    Parallel h j r k p a (chargeInitial r z u w p C) (initialCoeff r f) (initialCoeff r F) := by
  refine ⟨tame_initial b d.base,tame_initial b d.cover,?_⟩
  intro x v
  let X := alongD r f x
  let Y := alongD r F (repeatInput h x)
  have q := pow_nonneg b.rate.pos.le j
  have z' : 0 ≤ 2*C/spanRadius r z u 2 :=
    div_nonneg (by linarith [d.base.nonneg]) (spanRadius_pos b.small b.two zero_lt_two).le
  have t : ‖X-Y‖ ≤ 2*C/spanRadius r z u 2*p^j :=
    (ContinuousMap.norm_le _ (mul_nonneg z' q)).mpr fun i => d.along b v i
  change ‖startL X-startL Y‖ ≤ _
  rw [← map_sub,chargeInitial,mul_assoc]
  exact (startL.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (t.trans (mul_le_mul_of_nonneg_right (le_max_left ..) q)) (norm_nonneg startL))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
