import KSVacuum.Tilt
import KSVacuum.WindowShift

/-!
# The one-insertion bound on a positive ring measure

The base measure need not be finite, which matters for the free
constant directions. Integrating a tangent line gives both discrete
Jensen and a version for a continuous translate of the insertion grid.
-/

noncomputable section
open MeasureTheory Real Finset
namespace KSVacuum.Oscillator

theorem exp_tangent (u x : ℝ) : exp u * (1 + (x-u)) ≤ exp x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-u)) (exp_pos u).le
  rwa [← exp_add,add_sub_cancel,add_comm (x-u)] at h

theorem integral_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hx : Integrable X μ) (he : Integrable (fun ω => exp (X ω)) μ) :
    exp (∫ ω, X ω ∂μ) ≤ ∫ ω, exp (X ω) ∂μ := by
  let z := ∫ ω, X ω ∂μ
  have h := integral_mono (((integrable_const (1:ℝ)).add (hx.sub (integrable_const z))).const_mul
    (exp z)) he (fun ω => exp_tangent z (X ω))
  have hi : Integrable (fun ω => X ω - z) μ := hx.sub (integrable_const z)
  simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul,integral_add (integrable_const _) hi,
    integral_sub hx (integrable_const z),integral_const,probReal_univ,one_smul] at h
  simpa [z] using h

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]

theorem discrete_jensen (x : ι → ℝ) : exp (avg x) ≤ avg (fun i => exp (x i)) := by
  have h := avg_mono (fun i => exp_tangent (avg x) (x i))
  rwa [avg_scale,avg_add,avg_const,avg_sub,avg_const,sub_self,add_zero,mul_one] at h

theorem ring_jensen [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ} {Z : ℝ}
    (hi : ∀ i, Integrable (fun ω => exp (X i ω)) μ)
    (he : ∀ i, (∫ ω, exp (X i ω) ∂μ) ≤ Z) :
    (∫ ω, exp (avg (fun i => X i ω)) ∂μ) ≤ Z := by
  let Y (ω : Ω) := avg (fun i => exp (X i ω))
  have hy : Integrable Y μ := (integrable_finsetSum univ (fun i _ => hi i)).const_mul _
  have h₁ : (∫ ω, Y ω ∂μ) ≤ Z := by
    unfold Y avg
    simp only [smul_eq_mul,integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    exact (avg_mono he).trans_eq (avg_const _)
  have hm (i : ι) : AEMeasurable (X i) μ := by
    simpa only [log_exp] using (hi i).aemeasurable.log
  have he' (ω : Ω) : exp (avg (fun i => X i ω)) ≤ Y ω :=
    discrete_jensen (fun i => X i ω)
  have hx : Integrable (fun ω => exp (avg (fun i => X i ω))) μ := by
    apply hy.mono'
    · exact ((univ.aemeasurable_fun_sum (fun i _ => hm i)).const_mul
        (Fintype.card ι : ℝ)⁻¹).exp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact he' ω
  exact (integral_mono hx hy he').trans h₁

end KSVacuum.Oscillator
