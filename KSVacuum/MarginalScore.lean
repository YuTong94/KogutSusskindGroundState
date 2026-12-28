import KSVacuum.TiltDerivative

/-!
# Scores of conditional marginals in the comparison of two boxes

Here all energies are already scaled to log weights. This makes the
interpolating tilt run from 0 to −1 with X equal to the difference
of the log weights.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace KSVacuum.Cube
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def logIntegral (μ : Measure Ω) (F : Ω → ℝ) := log (∫ ω, exp (F ω) ∂μ)

theorem score [IsFiniteMeasure μ] [NeZero μ] {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    {F G : ℝ → Ω → ℝ} {M B : ℝ}
    (hf : ∀ a ∈ s, Measurable (F a)) (hg : Measurable (G t))
    (hb : ∀ a ∈ s, ∀ ω, F a ω ≤ M ∧ |G a ω| ≤ B)
    (hd : ∀ a ∈ s, ∀ ω, HasDerivAt (fun u => F u ω) (G a ω) a) :
    HasDerivAt (fun u => logIntegral μ (F u)) (∫ ω, G t ω ∂μ.tilted (F t)) t := by
  have ht := mem_of_mem_nhds hs
  have hi : Integrable (fun ω => exp (F t ω)) μ := by
    apply (integrable_const (exp M)).mono' (hf t ht).exp.aestronglyMeasurable
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (hb t ht ω).1
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u ω => exp (F u ω)) (F' := fun u ω => exp (F u ω) * G u ω)
    hs (Eventually.mono hs (fun a ha => (hf a ha).exp.aestronglyMeasurable)) hi
    (((hf t ht).exp.mul hg).aestronglyMeasurable) (by
      refine Eventually.of_forall fun ω a ha => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (exp_le_exp.mpr (hb a ha ω).1) (hb a ha ω).2 (abs_nonneg _) (exp_pos _).le)
    (integrable_const (exp M * B)) (Eventually.of_forall fun ω a ha => (hd a ha ω).exp)
  unfold logIntegral
  convert he.2.log (integral_exp_pos hi).ne' using 1
  rw [integral_tilted, ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by dsimp only; rw [smul_eq_mul]; ring

theorem score_difference [NeZero μ] {f g Y Z : Ω → ℝ} {A B M D : ℝ}
    (hf : Integrable (fun ω => exp (f ω)) μ) (hg : Integrable (fun ω => exp (g ω)) μ)
    (hx : Measurable (f-g)) (hy : Measurable Y) (hz : Measurable Z)
    (hX : ∀ ω, |(f-g) ω| ≤ A) (hY : ∀ ω, |Y ω| ≤ B)
    (hd : ∀ ω, |Z ω - Y ω| ≤ D)
    (he : ∀ t ∈ Icc (-1:ℝ) 0, |covariance Y (f-g) (μ.tilted
      (f + fun ω => t*(f-g) ω))| ≤ M) :
    |(∫ ω, Z ω ∂μ.tilted g) - (∫ ω, Y ω ∂μ.tilted f)| ≤ M + D := by
  have := isProbabilityMeasure_tilted hf
  have := isProbabilityMeasure_tilted hg
  have k := interpolate_expectation (μ := μ.tilted f) (M := M) hx hy hX hY
    (by norm_num : (0:ℝ) < 1) (by
      intro t ht
      rw [tilted_tilted hf, one_mul]
      exact he t (by simpa using ht))
  have e : f + (fun ω => -1/(1:ℝ) * (f-g) ω) = g := by ext; simp
  have z : f + (fun ω => (0:ℝ) * (f-g) ω) = f := by ext; simp
  rw [tilted_tilted hf, e, tilted_tilted hf, z] at k
  have hi : Integrable Y (μ.tilted g) :=
    (integrable_const B).mono' hy.aestronglyMeasurable (Eventually.of_forall hY)
  have hj : Integrable (Z-Y) (μ.tilted g) :=
    (integrable_const D).mono' (hz.sub hy).aestronglyMeasurable (Eventually.of_forall hd)
  have hl : Integrable Z (μ.tilted g) := by simpa using hj.add hi
  have h := norm_integral_le_of_norm_le_const (μ := μ.tilted g) (f := fun ω => Z ω - Y ω)
    (C := D) (Eventually.of_forall hd)
  rw [Real.norm_eq_abs, integral_sub hl hi, probReal_univ, mul_one] at h
  exact (abs_sub_le _ _ _).trans ((add_le_add h k).trans_eq (add_comm _ _))

end KSVacuum.Cube
