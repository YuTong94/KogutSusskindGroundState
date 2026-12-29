import KSVacuum.EllipticSegment

/-!
# Parent boundary work on an affine interval at child spacing
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {P D : Slice N} {s : ℝ} {Z : Finset (Site N)}
namespace Segment
variable (B : Segment k r c Q U)

def work (F : ℝ → Fields N) (t : ℝ) :=
  (pair2 (tangent (F t)) (fun i => B.E i t)).re

def mixed (F H : ℝ → Fields N) (t : ℝ) :=
  (pair2 (tangent (H t)) (fun i => B.E i t)).re +
    c^2 * (⟪magneticCurl r N (F t),B.M t⟫_ℂ).re

variable {F H : ℝ → Fields N}

theorem work_deriv (h : HasDerivAt F (H t) t) :
    HasDerivAt (B.work F) (B.mixed F H t) t := by
  have a (i : Fin 3) := (apply_deriv (component i N) h).inner ℂ (B.E_deriv i t)
  have b : HasDerivAt (fun x => pair2 (tangent (F x)) (fun i => B.E i x))
      (((c^2:ℝ):ℂ) * ⟪magneticCurl r N (F t),B.M t⟫_ℂ +
        pair2 (tangent (H t)) (fun i => B.E i t)) t := by
    rw [B.level.curl,inner_smul_left,Complex.conj_ofReal,← pair2_rotate]
    simp only [pair2,tangent]
    convert (a 0).fun_add (a 1) using 1
    simp only [inner_smul_right]
    ring
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ b
  simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at d
  rw [mixed,add_comm]
  exact d

theorem work_ac (h : AbsolutelyContinuousOnInterval F 0 1) :
    AbsolutelyContinuousOnInterval (B.work F) 0 1 :=
  (absolute_inner (absolute_component 0 h) (B.E_ac 0)).add
    (absolute_inner (absolute_component 1 h) (B.E_ac 1))

theorem work_integrable (b : AbsolutelyContinuousOnInterval F 0 1) (d : AlmostDeriv F H) :
    IntervalIntegrable (B.mixed F H) MeasureTheory.volume 0 1 := by
  apply (B.work_ac b).intervalIntegrable_deriv.congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [d] with t ht v
  exact (B.work_deriv (ht (Set.uIoc_subset_uIcc v))).deriv

theorem work_integral (b : AbsolutelyContinuousOnInterval F 0 1) (d : AlmostDeriv F H) :
    (∫ t in (0:ℝ)..1, B.mixed F H t) = B.work F 1 - B.work F 0 := by
  refine Eq.trans ?_ (B.work_ac b).integral_deriv_eq_sub
  apply intervalIntegral.integral_congr_ae
  filter_upwards [d] with t ht v
  exact (B.work_deriv (ht (Set.uIoc_subset_uIcc v))).deriv.symm

end Segment

end KSVacuum.Uneven.Slab.Elliptic
