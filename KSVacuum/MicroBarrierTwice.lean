import KSVacuum.MicroBarrierSmooth

/-!
# Second derivatives of additive, multiplicative and exponential test profiles
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff

variable {f g : ℝ → ℝ} {s : ℝ} (h : ContDiffAt ℝ 2 f s) (k : ContDiffAt ℝ 2 g s)

include h

theorem deriv_of_two : DifferentiableAt ℝ f s := h.differentiableAt (by norm_num)

theorem deriv_twice : DifferentiableAt ℝ (deriv f) s :=
  (h.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

theorem twice_exp : deriv (deriv (fun t => exp (f t))) s =
    exp (f s) * (deriv (deriv f) s + deriv f s * deriv f s) := by
  have e : deriv (fun t => exp (f t)) =ᶠ[𝓝 s] (fun t => exp (f t) * deriv f t) :=
    (h.eventually (by simp)).mono fun _ d => (deriv_of_two d).hasDerivAt.exp.deriv
  refine e.deriv_eq.trans
    (((deriv_of_two h).hasDerivAt.exp.mul (deriv_twice h).hasDerivAt).deriv.trans ?_)
  ring

include k

theorem twice_add : deriv (deriv (fun t => f t + g t)) s =
    deriv (deriv f) s + deriv (deriv g) s := by
  have e : deriv (fun t => f t + g t) =ᶠ[𝓝 s] (fun t => deriv f t + deriv g t) := by
    filter_upwards [h.eventually (by simp),k.eventually (by simp)] with x d z
    exact deriv_add (deriv_of_two d) (deriv_of_two z)
  exact e.deriv_eq.trans (deriv_add (deriv_twice h) (deriv_twice k))

theorem twice_mul : deriv (deriv (fun t => f t * g t)) s =
    deriv (deriv f) s * g s + 2 * (deriv f s * deriv g s) + f s * deriv (deriv g) s := by
  have e : deriv (fun t => f t * g t) =ᶠ[𝓝 s]
      (fun t => deriv f t * g t + f t * deriv g t) := by
    filter_upwards [h.eventually (by simp),k.eventually (by simp)] with x d z
    exact deriv_mul (deriv_of_two d) (deriv_of_two z)
  have a := (deriv_twice h).hasDerivAt.mul (deriv_of_two k).hasDerivAt
  have b := (deriv_of_two h).hasDerivAt.mul (deriv_twice k).hasDerivAt
  refine e.deriv_eq.trans ((a.add b).deriv.trans ?_)
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
