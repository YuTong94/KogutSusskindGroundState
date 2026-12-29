import KSVacuum.MicroLocalDirectional
import KSVacuum.MicroLocalTail

/-!
# Marked angular derivatives decay in the distance between root and mark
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
variable {e : SpatialEdge N M} {i : Fin 3} {n : ℕ}

def chargeMark (r k l C : ℝ) := (2*C)/spanRadius r k l axisPrice

theorem chargeMark_nonneg (s : Small r) (t : k < l) (b : 0 ≤ C) :
    0 ≤ chargeMark r k l C :=
  div_nonneg (by positivity) (spanRadius_pos s t axisPrice_pos).le

theorem Tame.mark (d : Tame r l q a C f) (s : Small r) (t : k < l) (h : Level k)
    (p : 0 < q) (hx : Box r k x) (u : ¬NearSite a n e.1) (i : Fin 3) :
    ‖angularC e i f x‖ ≤ chargeMark r k l C*q^n := by
  have b : Agree a n x x := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have z : ‖(0 : Input N M)‖ ≤ axisPrice := by simpa using axisPrice_pos.le
  have m := d.direction_osc s t axisPrice_pos hx (hx.basis s h e i) hx z b (avoid_basis u i x)
  rw [_root_.map_zero,sub_zero] at m
  refine m.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.le _))
  exact div_le_div_of_nonneg_right (by linarith [d.nonneg]) (spanRadius_pos s t axisPrice_pos).le

variable {F : SpatialEdge N M → Source N M} (d : ∀ j, Tame r l q j.1 C (F j))
    (s : Small r) (t : k < l) (h : Level k) (u : 0 < q) (z : 9*q ≤ 1/2)
    (hx : Box r k x) (e : SpatialEdge N M) (i : Fin 3)
include d s t h u z hx

theorem mark_decay :
    Decay e.1 q (chargeMark r k l C) (fun j => ‖angularC e i (F j) x‖) :=
  ⟨u,z,chargeMark_nonneg s t (d e).nonneg,fun j => ((d j).angular s t h u e i).size hx,
    fun _ j b => (d j).mark s t h u hx (fun c => b c.symm) i⟩

theorem mark_change (hy : Box r k y) :
    Decay e.1 q (2*chargeMark r k l C)
      (fun j => ‖angularC e i (F j) x - angularC e i (F j) y‖) := by
  have b := mark_decay d s t h u z hx e i
  have c := mark_decay d s t h u z hy e i
  refine ⟨u,z,by linarith [b.nonneg],?_,?_⟩
  · intro j
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (b.size j) (c.size j))
  intro n j a
  rw [mul_assoc,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (b.tail n j a) (c.tail n j a))

end KSVacuum.Physical.MicroEuler.Locality
