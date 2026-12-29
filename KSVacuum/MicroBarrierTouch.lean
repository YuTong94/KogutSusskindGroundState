import KSVacuum.MicroBarrierMask

/-!
# A smooth test touching the clipped barrier on each open cylinder
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I] {A : LinkField I} {a l c R : ℝ} {L : Profile I}

def lower (A : LinkField I) (a c R : ℝ) (L : Profile I) : Profile I :=
  fun s Y => exp (L s Y) * mask A a c R univ Y

def probe (A : LinkField I) (a c R : ℝ) (L : Profile I) (e : I) : Profile I :=
  fun s Y => (exp (L s Y) * factor A a c R e Y) * mask A a c R (univ.erase e) Y

theorem Joint.mul_field {U : Profile I} (h : Joint l c U)
    {F : LinkField I → ℝ} (v : Continuous F) :
    Joint l c (fun s Y => U s Y * F Y) := by
  unfold Joint at h
  exact h.mul (v.comp continuous_snd)

variable (h : Smooth l c Set.univ L)
include h

omit [Fintype I] in
theorem Smooth.density : Smooth l c Set.univ (fun t X => exp (L t X)) :=
  fun t ht X hx => (h t ht X hx).rexp

theorem Smooth.lower_joint (A : LinkField I) (a R : ℝ) :
    Joint l c (lower A a c R L) :=
  h.density.joint.mul_field (mask_continuous ..)

theorem Smooth.probe_support (ha : 0 < a) (hc : 0 < c) (u : R ≤ π) (A : LinkField I) (e : I) :
    Supports (balls A R) e (restrictTime l c (lower A a c R L))
      (restrictTime l c (probe A a c R L e)) := by
  have m : Smooth l c Set.univ (fun t Y => exp (L t Y) * factor A a c R e Y) :=
    fun t ht Y hy => (h.density t ht Y hy).mul (factor_smooth ..)
  refine m.support (mask_continuous A a c R (univ.erase e)) (mask_ignores A a c R univ e)
    (h.lower_joint A a R) ?_ ?_
  · intro s _ Y
    rw [lower,mask_erase A a c R e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le) (mask_nonneg ..)
  intro s _ X hx Y hy
  have w : geodesic (A e) (Y e) < R := hy.symm ▸ balls_iff.mp hx e
  rw [lower,mask_erase A a c R e,clip_eq ha hc u e w,mul_assoc]

end Barrier

end KSVacuum.Physical.PW.Micro
