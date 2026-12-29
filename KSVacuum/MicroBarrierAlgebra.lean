import KSVacuum.MicroBarrierRules

/-!
# Closure under nonlinear combinations of local test functions
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} {U V : Profile I} {s : ℝ} {Y : LinkField I}
  (h : SmoothAt U s Y) (k : SmoothAt V s Y)

include h

theorem SmoothAt.rexp : SmoothAt (fun t X => exp (U t X)) s Y := by
  refine ⟨h.toRegularAt.rexp,h.near.mono fun _ d => d.rexp,h.value.rexp,?_,?_,?_⟩
  · exact (h.value.rexp.mul h.rate).congr_of_eventuallyEq
      (h.near.mono fun _ d => d.speed_exp)
  · intro e i
    exact (h.value.rexp.mul (h.first e i)).congr_of_eventuallyEq
      (h.near.mono fun _ d => d.grad_exp e i)
  intro e i
  exact (h.value.rexp.mul ((h.second e i).add ((h.first e i).mul (h.first e i)))).congr_of_eventuallyEq
    (h.near.mono fun _ d => d.second_exp e i)

include k

theorem SmoothAt.add : SmoothAt (fun t X => U t X + V t X) s Y := by
  have w := h.near.and k.near
  refine ⟨h.toRegularAt.add k.toRegularAt,w.mono fun _ d => d.1.add d.2,
    h.value.add k.value,?_,?_,?_⟩
  · exact (h.rate.add k.rate).congr_of_eventuallyEq (w.mono fun _ d => d.1.speed_add d.2)
  · intro e i
    exact ((h.first e i).add (k.first e i)).congr_of_eventuallyEq
      (w.mono fun _ d => d.1.grad_add d.2 e i)
  intro e i
  exact ((h.second e i).add (k.second e i)).congr_of_eventuallyEq
    (w.mono fun _ d => d.1.second_add d.2 e i)

theorem SmoothAt.mul : SmoothAt (fun t X => U t X * V t X) s Y := by
  have w := h.near.and k.near
  refine ⟨h.toRegularAt.mul k.toRegularAt,w.mono fun _ d => d.1.mul d.2,
    h.value.mul k.value,?_,?_,?_⟩
  · exact ((h.rate.mul k.value).add (h.value.mul k.rate)).congr_of_eventuallyEq
      (w.mono fun _ d => d.1.speed_mul d.2)
  · intro e i
    exact (((h.first e i).mul k.value).add (h.value.mul (k.first e i))).congr_of_eventuallyEq
      (w.mono fun _ d => d.1.grad_mul d.2 e i)
  intro e i
  have a := (h.second e i).mul k.value
  have b := (continuousAt_const (y := (2:ℝ))).mul ((h.first e i).mul (k.first e i))
  exact ((a.add b).add (h.value.mul (k.second e i))).congr_of_eventuallyEq
    (w.mono fun _ d => d.1.second_mul d.2 e i)

end Barrier

end KSVacuum.Physical.PW.Micro
