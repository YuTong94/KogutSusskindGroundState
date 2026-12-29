import KSVacuum.HopfInvariant
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Real.Sqrt

/-!
# Compact families of tests under concentrating Markov kernels
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf
variable {A E : Type} [PseudoMetricSpace A] [CompactSpace A]
  [PseudoMetricSpace E] [CompactSpace E] {f : A → E → ℝ}

theorem compact_modulus (hf : Continuous (Function.uncurry f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p q, |f u q-f u p| ≤ ε + C*dist p q := by
  obtain ⟨δ,d,m⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have a (u : A) (p : E) : |f u p| ≤ |B| := by
    rw [← Real.norm_eq_abs]
    exact (b (u,p) (Set.mem_univ _)).trans (le_abs_self B)
  refine ⟨2*|B|/δ,by positivity,fun u p q => ?_⟩
  by_cases h : dist p q < δ
  · have x : dist (u,q) (u,p) < δ := by
      rw [Prod.dist_eq,dist_self,dist_comm q,max_lt_iff]
      exact ⟨d,h⟩
    have y := m x
    rw [Real.dist_eq] at y
    exact y.le.trans (le_add_of_nonneg_right (by positivity))
  have k := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity : 0 ≤ 2*|B|/δ)
  rw [div_mul_cancel₀ _ d.ne'] at k
  linarith only [a u q,a u p,abs_sub (f u q) (f u p),k,hε]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]

structure Concentrates (μ : Measure E) (K : ℝ → E → E → ℝ) : Prop where
  continuous : ∀ {t}, 0 < t → ∀ p, Continuous (K t p)
  positive : ∀ {t}, 0 < t → t ≤ 1 → ∀ p q, 0 < K t p q
  mass : ∀ {t}, 0 < t → ∀ p, (∫ q, K t p q ∂μ) = 1
  moment : ∃ B : ℝ, ∀ {t}, 0 < t → 36*t ≤ 1 → ∀ p q,
    dist p q * K t p q ≤ B * √t * K (36*t) p q

variable {K : ℝ → E → E → ℝ}

theorem Concentrates.uniform (h : Concentrates μ K)
    (hf : Continuous (Function.uncurry f)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u p, |(∫ q, K t p q * f u q ∂μ) - f u p| ≤ ε := by
  obtain ⟨C,c,modu⟩ := compact_modulus hf (half_pos hε)
  obtain ⟨B,b⟩ := h.moment
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), C * (B * √t) < ε/2 := by
    have l : Continuous (fun t : ℝ => C * (B * √t)) := by fun_prop
    exact l.continuousWithinAt.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [self_mem_nhdsWithin,e,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/36))] with t ht he ht'
  intro u p
  change 0 < t at ht
  change t < 1/36 at ht'
  have ht36 : 0 < 36*t := by positivity
  have cf : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  have r : (∫ q, K t p q * f u p ∂μ) = f u p := by
    rw [integral_mul_const,h.mass ht,one_mul]
  have hu : Integrable (fun q => K t p q * f u q) μ :=
    int_compact ((h.continuous ht p).mul cf)
  have hp : Integrable (fun q => K t p q * f u p) μ :=
    int_compact ((h.continuous ht p).mul continuous_const)
  rw [← r,← integral_sub hu hp,← Real.norm_eq_abs]
  have a : Integrable (fun q => ε/2 * K t p q) μ :=
    int_compact (continuous_const.mul (h.continuous ht p))
  have d : Integrable (fun q => C * (B * √t) * K (36*t) p q) μ :=
    int_compact (continuous_const.mul (h.continuous ht36 p))
  have ad : Integrable (fun q => ε/2*K t p q + C * (B * √t) * K (36*t) p q) μ := a.add d
  refine (norm_integral_le_of_norm_le ad ?_).trans ?_
  · filter_upwards with q
    have k := h.positive ht (by linarith) p q
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos k]
    apply (mul_le_mul_of_nonneg_left (modu u p q) k.le).trans
    linarith only [mul_le_mul_of_nonneg_left (b ht (by linarith) p q) c]
  rw [integral_add a d,integral_const_mul,integral_const_mul,h.mass ht,h.mass ht36]
  linarith

end KSVacuum.Physical.PW.Micro
