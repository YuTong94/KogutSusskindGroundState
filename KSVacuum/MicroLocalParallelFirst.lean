import KSVacuum.MicroLocalTwoPeriods
import KSVacuum.MicroLocalRepeat
import KSVacuum.MicroLocalBase

/-!
# The initial source comparison from exact momentum and a marked derivative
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

theorem parallel_momentum (s : Small r) (b : Level k) (v : 0 < p) (q : ratio r ≤ p)
    (e : SpatialEdge N M) (i : Fin 3) :
    Parallel h j r k p e.1 (chargeMomentum r)
      (momentumC r (downEdge h e) i) (momentumC r e i) := by
  have t := tame_momentum s b q e i
  refine ⟨tame_momentum s b q (downEdge h e) i,t,?_⟩
  intro x hx
  rw [momentumC,momentumC,motion_repeat h s (hx.admissible b s)]
  change ‖momentumC r (downEdge h e) i x - momentumC r (downEdge h e) i x‖ ≤ _
  rw [sub_self,norm_zero]
  exact mul_nonneg t.nonneg (pow_nonneg v.le _)

theorem parallel_first (s : Small r) (b : Level k) (t : Level z) (u : k < z)
    (v : 0 < p) (q : ratio r ≤ p) (fit : FitsWindow n m l (4*j))
    (e : SpatialEdge N M) :
    Parallel h j r k p e.1 (chargeFirst r k z)
      (edgeFirst r (downEdge h e)) (edgeFirst r e) := by
  have d (i : Fin 3) := (parallel_momentum (h := h) s t v q e i).angular s b u v fit
    (e := e) (NearSite.refl e.1 j) i
  exact ((Parallel.three v).sub (Parallel.sum (fun i _ => d i) (d 0).base.nonneg)).half

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
