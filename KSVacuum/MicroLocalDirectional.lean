import KSVacuum.MicroLocalAxis
import KSVacuum.MicroLocalCauchy
import KSVacuum.MicroLocalTame

/-!
# Directional estimates for marking a link or differentiating the characteristic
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
variable {L : ℝ} {v w : Input N M} {n : ℕ} (d : Tame r l q a C f)
  (s : Small r) (t : k < l) (u : 0 < L) (hx : Box r k x) (hv : ‖v‖ ≤ L)
include d s t u hx hv

theorem Tame.direction :
    ‖fderiv ℂ f x v‖ ≤ (2*C)/spanRadius r k l L := by
  have z : ‖(0 : Input N M)‖ ≤ L := by simpa using u.le
  have b := cauchy_two (x := x) (y := x) (v := v) (w := 0) (spanRadius_pos s t u)
    (fun _ h => d.smooth (hx.line s t u hv h)) (fun _ h => d.smooth (hx.line s t u z h))
    (fun _ h => (norm_sub_le ..).trans (add_le_add
      (d.size (hx.line s t u hv h)) (d.size (hx.line s t u z h))))
  simpa only [_root_.map_zero,sub_zero,two_mul] using b

theorem Tame.direction_osc (hy : Box r k y) (hw : ‖w‖ ≤ L)
    (b : Agree a n x y) (c : Agree a n v w) :
    ‖fderiv ℂ f x v - fderiv ℂ f y w‖ ≤ C / spanRadius r k l L * q^n := by
  rw [div_mul_eq_mul_div]
  exact cauchy_two (spanRadius_pos s t u)
    (fun _ h => d.smooth (hx.line s t u hv h)) (fun _ h => d.smooth (hy.line s t u hw h))
    fun z h => d.osc (hx.line s t u hv h) (hy.line s t u hw h) (b.line c z)

omit u hx hv in
theorem Tame.angular (h : Level k) (p : 0 < q) (e : SpatialEdge N M) (i : Fin 3) :
    Tame r k q a ((2*C)/spanRadius r k l axisPrice) (angularC e i f) := by
  have u := axisPrice_pos
  have z := spanRadius_pos s t u
  have c := d.nonneg
  refine ⟨by positivity,fun _ b => angularC_smooth (d.smooth (b.mono s t.le)) e i,
    fun _ b => d.direction s t u b (b.basis s h e i),?_⟩
  intro x y n hx hy b
  exact (d.direction_osc s t u hx (hx.basis s h e i) hy (hy.basis s h e i)
    b (b.basis e i)).trans (by gcongr; linarith)

end KSVacuum.Physical.MicroEuler.Locality
