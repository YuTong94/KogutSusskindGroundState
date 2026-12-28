import KSVacuum.TreeParseval

/-!
# A uniform differential estimate for the smooth quaternion logarithm
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas Filter Topology NormedSpace Metric

def read (q : ℍ) : Atlas.Color := fun i => Atlas.component i q

theorem read_smooth (n : ℕ) : ContDiff ℝ n read :=
  contDiff_pi.mpr fun i => component_smooth i n

theorem read_exp (a : ℍ) :
    HasDerivAt (fun t : ℝ => read (exp (t • ((1/2:ℝ) • a)))) (part a) 0 := by
  have d := (hasDerivAt_id' (0:ℝ)).smul_const (part a)
  rw [one_smul] at d
  refine d.congr_of_eventuallyEq ?_
  have t : Tendsto (fun t : ℝ => t • ((1/2:ℝ) • a)) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => t • ((1/2:ℝ) • a)) := by fun_prop
    simpa only [zero_smul] using c.tendsto (0:ℝ)
  filter_upwards [t.eventually logQ_exp] with z hz
  funext i
  change 2 * ⟪axisQ i,logQ (exp (z • ((1/2:ℝ) • a)))⟫_ℝ = _
  rw [hz]
  fin_cases i <;> simp [axisQ,part,Quaternion.inner_def] <;> ring

theorem read_identity (a : ℍ) :
    fderiv ℝ read 1 ((1/2:ℝ) • a) = part a := by
  have d : HasDerivAt (fun t : ℝ => exp (t • ((1/2:ℝ) • a))) ((1/2:ℝ) • a) 0 := by
    simpa using hasDerivAt_exp_smul_const ((1/2:ℝ) • a) (0:ℝ)
  have h := (((read_smooth 1).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 d)
  simp only [zero_smul,NormedSpace.exp_zero] at h
  exact h.unique (read_exp a)

structure LogBound (K : ℝ) : Prop where
  pos : 1 ≤ K
  size : ‖fderiv ℝ read 1‖ ≤ K
  change : ∀ q : ℍ, ‖q‖ = 1 → ‖fderiv ℝ read q - fderiv ℝ read 1‖ ≤ K * ‖q-1‖

theorem log_bound : ∃ K, LogBound K := by
  have c : ContDiff ℝ 1 (fderiv ℝ read) := (read_smooth 2).fderiv_right (by norm_num)
  obtain ⟨C,hC⟩ := c.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:ℍ) 1) (isCompact_closedBall _ _)
  refine ⟨max (max 1 ‖fderiv ℝ read 1‖) (C:ℝ),
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro q hq
  exact (hC.norm_sub_le (x := q) (by simpa [mem_closedBall] using hq.le)
    (y := 1) (by simp)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end KSVacuum.Physical.Slice
