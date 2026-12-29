import KSVacuum.MicroLocalParallelOps
import KSVacuum.MicroLocalRepeat
import KSVacuum.MicroLocalNext

/-!
# Propagation of the comparison through positive-order characteristic integrals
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

theorem Parallel.transported (v : Box r k x) (t : I) :
    ‖MicroEuler.transported r f x t - MicroEuler.transported r F (repeatInput h x) t‖ ≤
      C*p^j := by
  rw [transported_apply (b.source d.base v),
    transported_apply (b.source d.cover (repeat_box h v)),track_repeat h b.small
      (v.admissible b.inner b.small)]
  have q : faster p ≤ p := by nlinarith [b.rate.shrink,b.rate.faster_level.pos,b.rate.top,b.rate.pos]
  exact (d.change ((b.fit v t).mono b.small (b.two.trans b.three).le)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.rate.faster_level.pos.le q j) d.base.nonneg)

theorem Parallel.next (i : ℕ) :
    Parallel h j r k p a (chargeNext r u w p C i) (nextCoeff r i f) (nextCoeff r i F) := by
  refine ⟨tame_next b d.base i,tame_next b d.cover i,?_⟩
  intro x v
  let X := MicroEuler.transported r f x
  let Y := MicroEuler.transported r F (repeatInput h x)
  have q := pow_nonneg b.rate.pos.le j
  have m : ‖X-Y‖ ≤ C*p^j := (ContinuousMap.norm_le _ (mul_nonneg d.base.nonneg q)).mpr
    fun t => d.transported b v t
  change ‖rowL i X-rowL i Y‖ ≤ _
  rw [← map_sub,chargeNext,mul_assoc]
  exact ((rowL i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (m.trans (mul_le_mul_of_nonneg_right (le_max_left ..) q)) (norm_nonneg (rowL i)))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
