import KSVacuum.MicroBarrierTwice

/-!
# Angular chain and product rules in a single edge
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} {U V : Profile I} {s : ℝ} {Y : LinkField I}

theorem grad_twice (e : I) (i : Fin 3) (U : Profile I) (s : ℝ) (Y : LinkField I) :
    grad e i (grad e i U) s Y =
      deriv (deriv (fun t => U s (turnAt e i t Y))) 0 := by
  change deriv (fun t => diff e i (U s) (turnAt e i t Y)) 0 = _
  simp_rw [diff_turnAt]

variable (h : RegularAt U s Y) (k : RegularAt V s Y)
include h

theorem RegularAt.rexp : RegularAt (fun t X => exp (U t X)) s Y :=
  ⟨h.time.exp,fun e i => (h.axis e i).exp⟩

theorem RegularAt.speed_exp :
    speed (fun t X => exp (U t X)) s Y = exp (U s Y) * speed U s Y :=
  h.time.hasDerivAt.exp.deriv

theorem RegularAt.grad_exp (e : I) (i : Fin 3) :
    grad e i (fun t X => exp (U t X)) s Y = exp (U s Y) * grad e i U s Y := by
  simpa only [turnAt_zero] using! (h.along e i).exp.deriv

theorem RegularAt.second_exp (e : I) (i : Fin 3) :
    grad e i (grad e i (fun t X => exp (U t X))) s Y =
      exp (U s Y) * (grad e i (grad e i U) s Y + grad e i U s Y * grad e i U s Y) := by
  rw [grad_twice,grad_twice]
  simpa only [turnAt_zero] using! twice_exp (h.axis e i)

include k

theorem RegularAt.add : RegularAt (fun t X => U t X + V t X) s Y :=
  ⟨h.time.add k.time,fun e i => (h.axis e i).add (k.axis e i)⟩

theorem RegularAt.speed_add :
    speed (fun t X => U t X + V t X) s Y = speed U s Y + speed V s Y :=
  deriv_add h.time k.time

theorem RegularAt.grad_add (e : I) (i : Fin 3) :
    grad e i (fun t X => U t X + V t X) s Y = grad e i U s Y + grad e i V s Y :=
  ((h.along e i).add (k.along e i)).deriv

theorem RegularAt.second_add (e : I) (i : Fin 3) :
    grad e i (grad e i (fun t X => U t X + V t X)) s Y =
      grad e i (grad e i U) s Y + grad e i (grad e i V) s Y := by
  rw [grad_twice,grad_twice,grad_twice]
  exact twice_add (h.axis e i) (k.axis e i)

theorem RegularAt.mul : RegularAt (fun t X => U t X * V t X) s Y :=
  ⟨h.time.mul k.time,fun e i => (h.axis e i).mul (k.axis e i)⟩

theorem RegularAt.speed_mul :
    speed (fun t X => U t X * V t X) s Y = speed U s Y * V s Y + U s Y * speed V s Y :=
  deriv_mul h.time k.time

theorem RegularAt.grad_mul (e : I) (i : Fin 3) :
    grad e i (fun t X => U t X * V t X) s Y =
      grad e i U s Y * V s Y + U s Y * grad e i V s Y := by
  simpa only [turnAt_zero] using! ((h.along e i).mul (k.along e i)).deriv

theorem RegularAt.second_mul (e : I) (i : Fin 3) :
    grad e i (grad e i (fun t X => U t X * V t X)) s Y =
      grad e i (grad e i U) s Y * V s Y + 2 * (grad e i U s Y * grad e i V s Y) +
        U s Y * grad e i (grad e i V) s Y := by
  rw [grad_twice,grad_twice,grad_twice]
  simpa only [turnAt_zero] using! twice_mul (h.axis e i) (k.axis e i)

end Barrier

end KSVacuum.Physical.PW.Micro
