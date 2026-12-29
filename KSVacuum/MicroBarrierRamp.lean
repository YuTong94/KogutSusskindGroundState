import KSVacuum.MicroBarrierExtension
import KSVacuum.MicroBarrierBracket

/-!
# Scalar time corrections leave the spatial test operator unchanged
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

def ramp (x y l s : ℝ) := x*(s^4-l^4) + y*(s-l)

@[simp] theorem ramp_base (x y l : ℝ) : ramp x y l l = 0 := by simp [ramp]

theorem ramp_smooth (x y l : ℝ) : ContDiff ℝ 1 (ramp x y l) := by
  unfold ramp
  fun_prop

theorem ramp_rate (x y l s : ℝ) : deriv (ramp x y l) s = 4*x*s^3 + y := by
  have h := ((((hasDerivAt_pow 4 s).sub_const (l^4)).const_mul x).add
    (((hasDerivAt_id' s).sub_const l).const_mul y)).deriv
  exact h.trans (by norm_num; ring)

variable {I : Type} {L : Profile I} {Y : LinkField I} {s c l : ℝ} (x y : ℝ)

def adjusted (L : Profile I) (x y l : ℝ) : Profile I :=
  fun t X => L t X + ramp x y l t

@[simp] theorem adjusted_base (L : Profile I) (l : ℝ) : adjusted L x y l l = L l := by
  funext Y
  simp [adjusted]

theorem Smooth.adjusted_of_smooth {D : Set (LinkField I)} (h : Smooth l c D L) :
    Smooth l c D (adjusted L x y l) :=
  fun t ht Y hy => (h t ht Y hy).add (SmoothAt.ofTime (ramp_smooth x y l).contDiffAt)

theorem diff_adjusted (L : Profile I) (l s : ℝ) (e : I) (i : Fin 3) :
    diff e i (adjusted L x y l s) = diff e i (L s) := by
  funext Y
  exact deriv_add_const _

theorem drift_adjusted (L : Profile I) (l s a : ℝ) (e : I) (F : LinkField I → ℝ) :
    drift e a (adjusted L x y l s) F = drift e a (L s) F := by
  funext X
  simp only [drift,pairAt,diff_adjusted]

theorem residual_adjusted [Fintype I] (h : RegularAt L s Y) (a l : ℝ) (V : LinkField I → ℝ) :
    residual a V (adjusted L x y l) s Y = residual a V L s Y + 4*x*s^3 + y := by
  have d : speed (adjusted L x y l) s Y = speed L s Y + (4*x*s^3+y) :=
    (h.time.hasDerivAt.add ((ramp_smooth x y l).differentiable one_ne_zero s).hasDerivAt).deriv.trans
      (by rw [ramp_rate]; rfl)
  simp only [residual,d,fieldLap,lapAt_diff,diff_adjusted,pairing,pairAt]
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
