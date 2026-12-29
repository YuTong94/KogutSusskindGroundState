import KSVacuum.MicroBarrierTouch

/-!
# Summing the lower energy inequality without differentiating clipped factors
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I] {A Y : LinkField I} {a c s R δ : ℝ} {L : Profile I}
  (ha : 0 < a) (hc : 0 < c) (u : R ≤ π) (h : RegularAt L s Y)
  (z : Y ∈ balls A R)
include ha hc u h z

theorem probe_coordinate (e : I)
    (w : -δ * factor A a c R e Y ≤ drift e a (L s) (factor A a c R e) Y) :
    (a/2 * lapAt e (fun X => exp (L s X)) Y - exp (L s Y) * δ) * mask A a c R univ Y ≤
      a/2 * lapAt e (probe A a c R L e s) Y := by
  have p := mask_ignores A a c R univ e
  have f := (factor_smooth a c R e s A Y).toRegularAt
  unfold probe
  rw [p.lap,← mul_assoc,h.test f e a,mask_erase A a c R e,
    clip_eq ha hc u e (balls_iff.mp z e),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mask_nonneg ..)
  linarith only [mul_le_mul_of_nonneg_left w (exp_pos (L s Y)).le]

variable (w : ∀ e, -δ * factor A a c R e Y ≤ drift e a (L s) (factor A a c R e) Y)
include w

theorem probe_sum :
    (a/2 * fieldLap (fun X => exp (L s X)) Y - (Fintype.card I:ℝ) * exp (L s Y) * δ) *
      mask A a c R univ Y ≤ a/2 * ∑ e, lapAt e (probe A a c R L e s) Y := by
  have v := sum_le_sum (s := univ) (fun e _ => probe_coordinate ha hc u h z e (w e))
  rw [← sum_mul,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at v
  rwa [fieldLap,mul_assoc (Fintype.card I:ℝ)]

theorem probe_subsolution {V : LinkField I → ℝ}
    (b : residual a V L s Y ≤ -(Fintype.card I:ℝ)*δ) :
    speed (fun t X => exp (L t X)) s Y * mask A a c R univ Y ≤
      a/2 * (∑ e, lapAt e (probe A a c R L e s) Y) - V Y/a * lower A a c R L s Y := by
  have d := mul_le_mul_of_nonneg_left b (exp_pos (L s Y)).le
  rw [← residual_pde h] at d
  have v := mul_le_mul_of_nonneg_right d (mask_nonneg A a c R univ Y)
  rw [lower]
  linarith only [v,probe_sum ha hc u h z w]

end Barrier

end KSVacuum.Physical.PW.Micro
