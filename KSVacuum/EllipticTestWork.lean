import KSVacuum.EllipticAbsolute

/-!
# Integration by parts against zero-endpoint absolutely continuous variations
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
open Filter
variable {F D' : ℝ → Fields N}

def mixed (k : ℕ) (c : ℝ) (Q U : Slice N) (F H : ℝ → Fields N) (t : ℝ) :=
  (pair2 (tangent (H t)) (speed k c t Q U)).re +
    c^2 * (⟪magneticCurl k N (F t),magnetic k c t Q U⟫_ℂ).re

theorem test_deriv (k : ℕ) (c : ℝ) (Q U : Slice N)
    (h : HasDerivAt F (D' t) t) :
    HasDerivAt (testWork k c Q U F) (mixed k c Q U F D' t) t := by
  have a (i : Fin 3) := (apply_deriv (component i N) h).inner ℂ (slabVelocity_deriv k c t i Q U)
  have b : HasDerivAt (fun r => pair2 (tangent (F r)) (speed k c r Q U))
      (((c^2:ℝ):ℂ) * ⟪magneticCurl k N (F t),magnetic k c t Q U⟫_ℂ +
        pair2 (tangent (D' t)) (speed k c t Q U)) t := by
    rw [← pair2_rotate,← pair2_right_smul]
    simp only [pair2,tangent,speed]
    convert (a 0).fun_add (a 1) using 1
    ring
  have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ b
  simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at r
  rw [mixed,add_comm]
  exact r

def Vanishes (x : Fields N) := component 0 N x = 0 ∧ component 1 N x = 0

theorem test_zero (k : ℕ) (c t : ℝ) (Q U : Slice N) (h : Vanishes (F t)) :
    testWork k c Q U F t = 0 := by
  simp only [testWork,pair2,tangent,h.1,h.2,inner_zero_left,add_zero,Complex.zero_re]

def AlmostDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : ℝ → E) :=
  ∀ᵐ t : ℝ, t ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt u (v t) t

theorem integral_mixed (k : ℕ) (c : ℝ) (Q U : Slice N)
    (b : AbsolutelyContinuousOnInterval F 0 1) (d : AlmostDeriv F D')
    (u : Vanishes (F 0)) (v : Vanishes (F 1)) :
    (∫ t in (0:ℝ)..1, mixed k c Q U F D' t) = 0 := by
  have a := (absolute_work k c Q U b).integral_deriv_eq_sub
  rw [test_zero k c 0 Q U u,test_zero k c 1 Q U v,sub_zero] at a
  refine Eq.trans ?_ a
  apply intervalIntegral.integral_congr_ae
  filter_upwards [d] with t ht r
  exact (test_deriv k c Q U (ht (Set.uIoc_subset_uIcc r))).deriv.symm

theorem integrable_mixed (k : ℕ) (c : ℝ) (Q U : Slice N)
    (b : AbsolutelyContinuousOnInterval F 0 1) (d : AlmostDeriv F D') :
    IntervalIntegrable (mixed k c Q U F D') MeasureTheory.volume 0 1 := by
  apply (absolute_work k c Q U b).intervalIntegrable_deriv.congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [d] with t ht r
  exact (test_deriv k c Q U (ht (Set.uIoc_subset_uIcc r))).deriv

end KSVacuum.Uneven.Slab.Elliptic
