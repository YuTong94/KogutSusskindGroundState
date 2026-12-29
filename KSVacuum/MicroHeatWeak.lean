import KSVacuum.MicroHeatVariable

/-!
# Weak convergence with weights having a joint limit only on the diagonal
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf
variable {E : Type} [PseudoMetricSpace E] {f : ℝ → E → ℝ} {p : E} {z B ε a : ℝ}

/-- A bounded, possibly discontinuous weight can be localized at its one point
of joint continuity. This also handles restrictions to a neighborhood of that point. -/
theorem weighted_modulus
    (h : Tendsto (Function.uncurry f) (𝓝[>] (0:ℝ) ×ˢ 𝓝 p) (𝓝 z))
    (b : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, |f t q| ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, |f t q-z| ≤ ε + C*dist q p := by
  obtain ⟨s,hs,u,hu,m⟩ := Filter.mem_prod_iff.mp (Metric.tendsto_nhds.mp h ε hε)
  obtain ⟨δ,d,sub⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨(|B|+|z|)/δ,?_⟩
  filter_upwards [hs,b] with t ht bt
  intro q
  by_cases w : dist q p < δ
  · have v : dist (f t q) z < ε := m (show (t,q) ∈ s ×ˢ u from ⟨ht,sub w⟩)
    rw [Real.dist_eq] at v
    exact v.le.trans (le_add_of_nonneg_right (by positivity))
  have k := mul_le_mul_of_nonneg_left (le_of_not_gt w) (by positivity : 0 ≤ (|B|+|z|)/δ)
  rw [div_mul_cancel₀ _ d.ne'] at k
  linarith only [abs_sub (f t q) z,bt q,le_abs_self B,hε,k]

variable [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {K : ℝ → E → E → ℝ}

theorem Concentrates.weighted (k : Concentrates μ K) (ha : 0 < a)
    (h : Tendsto (Function.uncurry f) (𝓝[>] (0:ℝ) ×ˢ 𝓝 p) (𝓝 z))
    (b : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, |f t q| ≤ B)
    (i : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (fun q => K (a*t) p q * f t q) μ) :
    Tendsto (fun t => ∫ q, K (a*t) p q * f t q ∂μ) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C,e⟩ := weighted_modulus h b (by positivity : 0 < ε/3)
  let g := fun q => ε/3 + C*dist q p
  have c : Continuous g := continuous_const.add
    (continuous_const.mul (continuous_id.dist continuous_const))
  have d : Continuous (Function.uncurry (fun _ : Unit => g)) := c.comp continuous_snd
  filter_upwards [e,i,(positive_scale ha).eventually (k.uniform d (by positivity : 0 < ε/3)),
    (positive_scale ha).eventually (Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one))]
    with t ht it m w
  have v : 0 < a*t := w.1
  have j : Integrable (fun q => K (a*t) p q * z) μ :=
    int_compact ((k.continuous v p).mul continuous_const)
  have y : (∫ q, K (a*t) p q * z ∂μ) = z := by rw [integral_mul_const,k.mass v,one_mul]
  rw [Real.dist_eq,← y,← integral_sub it j,← Real.norm_eq_abs]
  have r : Integrable (fun q => K (a*t) p q * g q) μ :=
    int_compact ((k.continuous v p).mul c)
  refine (norm_integral_le_of_norm_le r ?_).trans_lt ?_
  · filter_upwards with q
    have u := k.positive v w.2.le p q
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos u]
    exact mul_le_mul_of_nonneg_left (ht q) u.le
  have l : g p = ε/3 := by simp [g]
  have q := (abs_le.mp (m () p)).2
  rw [l] at q
  linarith only [q,hε]

end KSVacuum.Physical.PW.Micro
