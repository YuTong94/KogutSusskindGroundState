import KSVacuum.MicroBarrierClock

/-!
# Product formula for the logarithmic drift operator on one angular coordinate
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} {U V : Profile I} {s : ℝ} {Y : LinkField I}

theorem lapAt_grad (e : I) (U : Profile I) (s : ℝ) (Y : LinkField I) :
    lapAt e (U s) Y = ∑ i, grad e i (grad e i U) s Y := lapAt_diff ..

theorem pairAt_grad (e : I) (U V : Profile I) (s : ℝ) (Y : LinkField I) :
    pairAt e (U s) (V s) Y = ∑ i, grad e i U s Y * grad e i V s Y := rfl

def drift (e : I) (a : ℝ) (L G : LinkField I → ℝ) (Y : LinkField I) :=
  a/2 * lapAt e G Y + a * pairAt e L G Y

variable (h : RegularAt U s Y) (k : RegularAt V s Y)
include h

theorem RegularAt.lap_exp (e : I) :
    lapAt e (fun X => exp (U s X)) Y =
      exp (U s Y) * (lapAt e (U s) Y + pairAt e (U s) (U s) Y) := by
  rw [lapAt_grad e (fun t X => exp (U t X)),lapAt_grad,pairAt_grad]
  simp only [h.second_exp,← mul_sum,sum_add_distrib]

theorem RegularAt.pair_exp (e : I) (F : LinkField I → ℝ) :
    pairAt e (fun X => exp (U s X)) F Y = exp (U s Y) * pairAt e (U s) F Y := by
  rw [pairAt,pairAt,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change grad e i (fun t X => exp (U t X)) s Y * _ = _
  rw [h.grad_exp,mul_assoc]
  rfl

include k

theorem RegularAt.lap_mul (e : I) :
    lapAt e (fun X => U s X * V s X) Y =
      lapAt e (U s) Y * V s Y + 2 * pairAt e (U s) (V s) Y + U s Y * lapAt e (V s) Y := by
  rw [lapAt_grad e (fun t X => U t X * V t X),lapAt_grad,lapAt_grad,pairAt_grad]
  simp only [h.second_mul k,sum_add_distrib,← sum_mul,← mul_sum]

theorem RegularAt.test (e : I) (a : ℝ) :
    a/2 * lapAt e (fun X => exp (U s X) * V s X) Y =
      a/2 * lapAt e (fun X => exp (U s X)) Y * V s Y +
        exp (U s Y) * drift e a (U s) (V s) Y := by
  rw [h.rexp.lap_mul k,h.pair_exp,drift]
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
