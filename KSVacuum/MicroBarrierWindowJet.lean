import KSVacuum.MicroBarrierWindow
import KSVacuum.MicroBarrierProductRule

/-!
# Coordinate derivatives of the exponential window
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} {s : ℝ} {Y : LinkField I} {U : Profile I} (a c d : ℝ)

theorem window_form (U : Profile I) :
    (fun t X => window a c d (U t X)) =
      fun t X => 1 + (-1) * exp (steepness a c * (U t X + (-d))) := by
  simp only [window,sub_eq_add_neg,neg_one_mul]

theorem SmoothAt.window (h : SmoothAt U s Y) :
    SmoothAt (fun t X => window a c d (U t X)) s Y := by
  rw [window_form]
  exact (SmoothAt.const 1).add ((SmoothAt.const (-1)).mul
    (((SmoothAt.const (steepness a c)).mul (h.add (SmoothAt.const (-d)))).rexp))

variable (h : RegularAt U s Y)
include h

theorem RegularAt.grad_window (e : I) (i : Fin 3) :
    grad e i (fun t X => window a c d (U t X)) s Y =
      -exp (steepness a c * (U s Y-d)) * steepness a c * grad e i U s Y := by
  have y := h.add (RegularAt.const (-d))
  have v := (RegularAt.const (steepness a c)).mul y
  have w := (RegularAt.const (-1)).mul v.rexp
  rw [window_form,(RegularAt.const 1).grad_add w,
    (RegularAt.const (-1)).grad_mul v.rexp,v.grad_exp,
    (RegularAt.const (steepness a c)).grad_mul y,h.grad_add (RegularAt.const (-d))]
  simp only [grad_time,zero_mul,zero_add,add_zero,sub_eq_add_neg]
  ring

theorem RegularAt.second_window (e : I) (i : Fin 3) :
    grad e i (grad e i (fun t X => window a c d (U t X))) s Y =
      -exp (steepness a c * (U s Y-d)) * steepness a c *
      (grad e i (grad e i U) s Y + steepness a c * (grad e i U s Y * grad e i U s Y)) := by
  have y := h.add (RegularAt.const (-d))
  have v := (RegularAt.const (steepness a c)).mul y
  have w := (RegularAt.const (-1)).mul v.rexp
  rw [window_form,(RegularAt.const 1).second_add w,
    (RegularAt.const (-1)).second_mul v.rexp]
  simp only [grad_time,zero_mul,mul_zero,zero_add]
  rw [v.second_exp,(RegularAt.const (steepness a c)).second_mul y]
  simp only [grad_time,zero_mul,mul_zero,zero_add]
  rw [(RegularAt.const (steepness a c)).grad_mul y,
    h.second_add (RegularAt.const (-d)),h.grad_add (RegularAt.const (-d))]
  simp only [grad_time,zero_mul,zero_add,add_zero,sub_eq_add_neg]
  ring

theorem RegularAt.window_drift (e : I) (L : LinkField I → ℝ) :
    drift e a L (fun X => window a c d (U s X)) Y =
      -exp (steepness a c * (U s Y-d)) * steepness a c *
      (a/2 * lapAt e (U s) Y + a*steepness a c/2 * pairAt e (U s) (U s) Y +
        a * pairAt e L (U s) Y) := by
  have z : pairAt e L (fun X => window a c d (U s X)) Y =
      -exp (steepness a c * (U s Y-d)) * steepness a c * pairAt e L (U s) Y := by
    rw [pairAt,pairAt,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ * grad e i (fun t X => window a c d (U t X)) s Y = _
    rw [h.grad_window]
    exact mul_left_comm ..
  rw [drift,z,lapAt_grad e (fun t X => window a c d (U t X)),lapAt_grad,pairAt_grad]
  simp only [h.second_window,← mul_sum,sum_add_distrib]
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
