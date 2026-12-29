import KSVacuum.MicroBarrierProbe
import KSVacuum.MicroBarrierStep

/-!
# Upper and lower tests as deterministic subsolutions
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} [Fintype I] {A Y : LinkField I} {a l c s R δ : ℝ} {L : Profile I}
  {V : LinkField I → ℝ} {D : Set (LinkField I)}

/-- The upper test enters the one-sided comparison with a minus sign. -/
def upper (L : Profile I) : Profile I := fun t X => exp (L t X) * (-1)

theorem upper_inequality (h : RegularAt L s Y) (p : 0 ≤ residual a V L s Y) :
    speed (upper L) s Y ≤ a/2 * (∑ e, lapAt e (upper L s) Y) - V Y/a * upper L s Y := by
  have m := mul_nonneg (exp_pos (L s Y)).le p
  rw [← residual_pde h] at m
  have q (e : I) : lapAt e (upper L s) Y = lapAt e (fun X => exp (L s X)) Y * (-1) := by
    have d : Ignores e (fun _ => -1) := fun _ _ => rfl
    exact d.lap (fun X => exp (L s X)) Y
  simp only [q,← sum_mul]
  have w : speed (upper L) s Y = speed (fun t X => exp (L t X)) s Y * (-1) :=
    deriv_mul_const_field _
  rw [w,upper]
  unfold fieldLap at m
  linarith only [m]

variable (h : Smooth l c Set.univ L)
include h

theorem upper_test (p : ∀ s ∈ Set.Icc l c, ∀ Y ∈ D, 0 ≤ residual a V L s Y) :
    Subsolution D a l c V (upper L) := by
  have u : Smooth l c Set.univ (upper L) :=
    fun t ht X hx => (h.density t ht X hx).mul (SmoothAt.const (-1))
  refine ⟨u.joint,fun _ _ _ _ => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by norm_num),
    speed (upper L),fun _ => upper L,u.rate,?_,u.self_support D,?_⟩
  · exact fun Y _ s hs => (u s hs Y trivial).time.hasDerivAt
  exact fun s hs Y hy => upper_inequality (h s hs Y trivial).toRegularAt (p s hs Y hy)

theorem lower_test (ha : 0 < a) (hc : 0 < c) (hr : 0 < R) (u : R ≤ π)
    (p : ∀ s ∈ Set.Icc l c, ∀ Y ∈ balls A R, residual a V L s Y ≤ -(Fintype.card I:ℝ) * δ)
    (w : ∀ s ∈ Set.Icc l c, ∀ Y ∈ balls A R, ∀ e,
      -δ * factor A a c R e Y ≤ drift e a (L s) (factor A a c R e) Y) :
    Subsolution (balls A R) a l c V (lower A a c R L) := by
  let P := fun t X => exp (L t X)
  refine ⟨h.lower_joint A a R,?_,fun t X => speed P t X * mask A a c R univ X,
    probe A a c R L,h.density.rate.mul_field (mask_continuous ..),?_,h.probe_support ha hc u A,?_⟩
  · intro t _ X hx
    rw [lower,mask_outside ha hc hr hx,mul_zero]
  · intro X _ t ht
    exact (h.density t ht X trivial).time.hasDerivAt.mul_const _
  exact fun t ht X hx => probe_subsolution ha hc u (h t ht X trivial).toRegularAt hx
    (w t ht X hx) (p t ht X hx)

end Barrier

end KSVacuum.Physical.PW.Micro
