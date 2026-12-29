import KSVacuum.MicroLocalMark
import KSVacuum.MicroLocalRate

/-!
# Volume-independent localization of the sum after one angular marking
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

def chargeSum (r k l p C : ℝ) := 38*(2*chargeMark r k l C)/p

theorem sum_marked {F : SpatialEdge N M → Source N M}
    (d : ∀ j, Tame r l (faster p) j.1 C (F j))
    (s : Small r) (t : k < l) (h : Level k) (v : Level p)
    (e : SpatialEdge N M) (i : Fin 3) :
    Tame r k p e.1 (chargeSum r k l p C) (fun x => ∑ j, angularC e i (F j) x) := by
  have c := chargeMark_nonneg s t (d e).nonneg
  have u := v.faster_level.pos
  have m := v.pos
  unfold chargeSum
  refine ⟨by positivity,fun _ b => ContDiffAt.sum (fun j _ =>
    ((d j).angular s t h u e i).smooth b),?_,?_⟩
  · intro x hx
    have b := (mark_decay d s t h u v.count hx e i).total
    refine (norm_sum_le ..).trans (b.trans ((le_div_iff₀ m).mpr ?_))
    exact (mul_le_of_le_one_right (by positivity) v.top.le).trans (by linarith)
  intro x y n hx hy a
  rw [← Finset.sum_sub_distrib]
  have b := mark_change d s t h u v.count hx e i hy
  refine (norm_sum_le ..).trans ((b.split (n := n/2) ?_).trans
    (half_rate v v.shrink (by positivity) (by positivity) n))
  intro j hj
  have z := ((d j).angular s t h u e i).osc hx hy
    (a.restrict hj (k := n/2) (by omega))
  exact z.trans (mul_le_mul_of_nonneg_right
    (show chargeMark r k l C ≤ 2*chargeMark r k l C by linarith) (by positivity))

end KSVacuum.Physical.MicroEuler.Locality
