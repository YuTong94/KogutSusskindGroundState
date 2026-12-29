import KSVacuum.MicroEulerVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The linear part of the endpoint term is the final momentum
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

def momentum (w d : RealField N M) := ∑ e, 4*⟪w e,d e⟫

theorem flux_deriv {u : ℝ → ℍ} {q : ℍ} {t : ℝ} (h : HasDerivAt u q t) (w : ℍ) :
    HasDerivAt (fun x => flux 1 w (u x - u t)) (4*⟪w,q⟫) t := by
  have f := h.sub_const (u t)
  have g := (hasDerivAt_const t w).inner ℝ f
  have k := ((g.const_mul 4).sub ((f.inner ℝ f).const_mul (2*(1-1/2:ℝ))))
  simp only [sub_self,inner_zero_left,inner_zero_right,add_zero,mul_zero,sub_zero] at k
  exact k

theorem endpointTerm_deriv {U : ℝ → RealField N M} {t : ℝ} (d : HasDerivAt U C t)
    (w : RealField N M) :
    HasDerivAt (fun x => endpointTerm w (U t) (U x)) (momentum w C) t := by
  unfold endpointTerm momentum
  exact HasDerivAt.fun_sum fun e _ => flux_deriv (hasDerivAt_pi.mp d e) _

theorem supporting_deriv {E F G H : ℝ → ℝ} {t f g : ℝ}
    (d : DifferentiableAt ℝ E t) (e : HasDerivAt F f t) (k : F t = 0)
    (b : HasDerivAt G g t) (c : DifferentiableAt ℝ H t)
    (m : ∀ᶠ x in 𝓝 t, F x + (G x-G t)*H x ≤ E x-E t) :
    HasDerivAt E (f + g*H t) t := by
  have w : IsLocalMin (fun x => E x - (F x + (G x-G t)*H x)) t := by
    filter_upwards [m] with x hx
    simp only [k,sub_self,zero_mul,add_zero,sub_zero]
    linarith only [hx]
  have a := w.hasDerivAt_eq_zero (d.hasDerivAt.sub
    (e.add ((b.sub_const (G t)).mul c.hasDerivAt)))
  simp only [sub_self,zero_mul,add_zero,sub_eq_zero] at a
  exact a ▸ d.hasDerivAt

end KSVacuum.Physical.MicroEuler
