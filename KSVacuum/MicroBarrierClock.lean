import KSVacuum.MicroBarrierAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth time weights and the logarithmic slope of the Haar prefactor
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff

variable {I : Type} {Y : LinkField I} {s a : ℝ} {f : ℝ → ℝ}

theorem RegularAt.ofTime (d : DifferentiableAt ℝ f s) :
    RegularAt (fun t _ => f t) s Y := ⟨d,fun _ _ => contDiffAt_const⟩

theorem RegularAt.const (u : ℝ) : RegularAt (fun _ _ => u) s Y :=
  RegularAt.ofTime (differentiableAt_const u)

@[simp] theorem grad_time (e : I) (i : Fin 3) (f : ℝ → ℝ) :
    grad e i (fun t _ => f t) = fun _ _ => 0 := by
  funext t X
  exact deriv_const _ _

theorem SmoothAt.ofTime (d : ContDiffAt ℝ 1 f s) :
    SmoothAt (fun t _ => f t) s Y := by
  have u : ContinuousAt (@Prod.fst ℝ (LinkField I)) (s,Y) := continuous_fst.continuousAt
  refine ⟨RegularAt.ofTime (d.differentiableAt one_ne_zero),?_,
    ContinuousAt.comp (f := Prod.fst) (x := (s,Y)) d.continuousAt u,?_,?_,?_⟩
  · exact (u.eventually (d.eventually (by simp))).mono fun z v =>
      RegularAt.ofTime (v.differentiableAt one_ne_zero)
  · exact ContinuousAt.comp (f := Prod.fst) (x := (s,Y))
      (d.derivWithin (m := 0) (by simp)).continuousAt u
  · intro e i
    rw [grad_time]
    exact continuousAt_const
  intro e i
  rw [grad_time e i f,grad_time e i (fun _ => 0)]
  exact continuousAt_const

theorem SmoothAt.const (u : ℝ) : SmoothAt (fun _ _ => u) s Y :=
  SmoothAt.ofTime contDiffAt_const

variable (I : Type) [Fintype I] (ha : 0 < a) (hs : 0 < s)
include ha hs

theorem normalization_germ :
    normalization I a =ᶠ[𝓝 s] (fun t =>
      (Fintype.card I:ℝ) * (log (2*√(8*π)) + (-((3:ℝ)/2)) * (log a + log t))) := by
  filter_upwards [lt_mem_nhds hs] with t ht
  rw [normalization,heatScale_rpow (mul_pos ha ht),← mul_assoc,log_mul (by positivity)
    (by positivity),log_rpow (mul_pos ha ht),log_mul ha.ne' ht.ne']

theorem normalization_smooth : ContDiffAt ℝ 1 (normalization I a) s := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (normalization_germ I ha hs)
  exact contDiffAt_const.mul (contDiffAt_const.add
    (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.log hs.ne'))))

theorem normalization_rate :
    deriv (normalization I a) s = -3 * (Fintype.card I:ℝ) / (2*s) := by
  have w := (((Real.hasDerivAt_log hs.ne').const_add (log a)).const_mul (-((3:ℝ)/2))).const_add
    (log (2*√(8*π)))
  refine (normalization_germ I ha hs).deriv_eq.trans
    ((w.const_mul (Fintype.card I:ℝ)).deriv.trans ?_)
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
