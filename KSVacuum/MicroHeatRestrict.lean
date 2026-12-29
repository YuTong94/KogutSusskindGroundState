import KSVacuum.MicroHeatCompose

/-!
# Charging exits only once through a signed complement
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

variable {D : Set GroupQ} (hD : MeasurableSet D)
include hD

theorem restrict_lower {f g : GroupQ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a : ∀ q ∈ D, f q ≤ g q) (b : ∀ q ∉ D, f q ≤ 0) :
    (∫ q, f q ∂probability) ≤ ∫ q in D, g q ∂probability := by
  have i : Integrable f probability := int_compact hf
  rw [← integral_add_compl hD i]
  refine (add_le_of_nonpos_right ?_).trans (setIntegral_mono_on i.integrableOn
    (int_compact hg) hD a)
  exact integral_nonpos_of_ae (ae_restrict_of_forall_mem hD.compl b)

/-- One backward step of a lower barrier for the killed transition. -/
theorem restrict_step {k f g : GroupQ → ℝ} (d : ℝ) (hk : Continuous k)
    (hf : Continuous f) (hg : Continuous g) (p : ∀ q, 0 ≤ k q)
    (m : (∫ q, k q ∂probability) = 1)
    (a : ∀ q, f q - d ≤ g q) (b : ∀ q ∉ D, f q ≤ d) :
    (∫ q, k q * f q ∂probability) - d ≤ ∫ q in D, k q * g q ∂probability := by
  have e := restrict_lower hD (hk.mul (hf.sub (continuous_const (y := d)))) (hk.mul hg)
    (fun q _ => mul_le_mul_of_nonneg_left (a q) (p q))
    (fun q h => mul_nonpos_of_nonneg_of_nonpos (p q) (sub_nonpos.mpr (b q h)))
  simp only [Pi.sub_apply,Pi.mul_apply,mul_sub] at e
  have a₀ : Integrable (fun q => k q * f q) probability := int_compact (hk.mul hf)
  have a₁ : Integrable (fun q => k q * d) probability := int_compact (hk.mul continuous_const)
  rw [integral_sub a₀ a₁,integral_mul_const,m,one_mul] at e
  exact e

/-- At a bridge midpoint both halves pay at most the free transition supremum
times the corresponding loss of mass. -/
theorem restrict_join {a b A B : GroupQ → ℝ} (M : ℝ)
    (ha : Continuous a) (hb : Continuous b) (hA : Continuous A) (hB : Continuous B)
    (p : ∀ q, 0 ≤ a q) (u : ∀ q, a q ≤ A q) (v : ∀ q, A q ≤ M)
    (r : ∀ q, 0 ≤ b q) (w : ∀ q, b q ≤ B q) (y : ∀ q, B q ≤ M)
    (mA : (∫ q, A q ∂probability) = 1) (mB : (∫ q, B q ∂probability) = 1) :
    (∫ q, A q * B q ∂probability) - M * (1 - ∫ q in D, a q ∂probability)
      - M * (1 - ∫ q in D, b q ∂probability) ≤ ∫ q in D, a q * b q ∂probability := by
  have t {x y : GroupQ → ℝ} (hx : Continuous x) (hy : Continuous y) :
      Continuous (fun q => x q*y q - M*x q - M*y q) :=
    ((hx.mul hy).sub (continuous_const.mul hx)).sub (continuous_const.mul hy)
  have z := restrict_lower hD (t hA hB) (t ha hb) (fun q _ => by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (u q)) (sub_nonneg.mpr (y q)),
      mul_nonneg (sub_nonneg.mpr (w q)) (sub_nonneg.mpr ((u q).trans (v q)))])
    (fun q _ => by
      have h := (p q).trans (u q)
      nlinarith only [mul_le_mul_of_nonneg_left (y q) h,
        mul_nonneg (h.trans (v q)) ((r q).trans (w q))])
  have e (μ : Measure GroupQ) [IsFiniteMeasure μ] {x y : GroupQ → ℝ}
      (hx : Continuous x) (hy : Continuous y) :
      (∫ q, x q*y q - M*x q - M*y q ∂μ) =
        (∫ q, x q*y q ∂μ) - M*(∫ q, x q ∂μ) - M*(∫ q, y q ∂μ) := by
    have f : Integrable (fun q => x q*y q) μ := int_compact (hx.mul hy)
    have g : Integrable (fun q => M*x q) μ := int_compact (continuous_const.mul hx)
    have k : Integrable (fun q => M*y q) μ := int_compact (continuous_const.mul hy)
    have h : Integrable (fun q => x q*y q - M*x q) μ := f.sub g
    rw [integral_sub h k,integral_sub f g,integral_const_mul,integral_const_mul]
  rw [e _ hA hB,e _ ha hb,mA,mB] at z
  linarith only [z]

end KSVacuum.Physical.PW.Micro
