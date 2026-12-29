import KSVacuum.ExponentialDensityMass

/-!
# Identifying a continuous density from its integrals on small sets
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)
open Metric
open scoped ENNReal
variable {d : ℝ} (h : LinkBox d) {V S : Set Color}

theorem pointwise {D : Color → ℝ≥0∞} (c : ContinuousAt D center) (v : V ∈ 𝓝 center)
    (e : ∀ S ⊆ V, MeasurableSet S → volume S = ∫⁻ x in S, D x) :
    D center = 1 := by
  rcases lt_trichotomy (D center) 1 with l|l|l
  · obtain ⟨a,u,t⟩ := exists_between l
    obtain ⟨δ,p,w⟩ := Metric.mem_nhds_iff.mp (inter_mem v (c.preimage_mem_nhds (gt_mem_nhds u)))
    have m := e (ball center δ) (fun _ h => (w h).1) measurableSet_ball
    have b : (∫⁻ x in ball center δ, D x) ≤ ∫⁻ _ in ball center δ, a :=
      setLIntegral_mono' measurableSet_ball fun _ h => le_of_lt (w h).2
    rw [← m,setLIntegral_const] at b
    have q := ENNReal.mul_lt_mul_left (Metric.measure_ball_pos volume center p).ne'
      measure_ball_lt_top.ne t
    rw [one_mul] at q
    exact (not_lt_of_ge b q).elim
  · exact l
  obtain ⟨a,t,u⟩ := exists_between l
  obtain ⟨δ,p,w⟩ := Metric.mem_nhds_iff.mp (inter_mem v (c.preimage_mem_nhds (lt_mem_nhds u)))
  have m := e (ball center δ) (fun _ h => (w h).1) measurableSet_ball
  have b : (∫⁻ _ in ball center δ, a) ≤ ∫⁻ x in ball center δ, D x :=
    setLIntegral_mono' measurableSet_ball fun _ h => le_of_lt (w h).2
  rw [← m,setLIntegral_const] at b
  have q := ENNReal.mul_lt_mul_left (Metric.measure_ball_pos volume center p).ne'
    measure_ball_lt_top.ne t
  rw [one_mul] at q
  exact (not_lt_of_ge b q).elim

def total (d : ℝ) (x : Color) :=
  ENNReal.ofReal |(fderiv ℝ fromCube x).det| * ENNReal.ofReal (haarJac d (fromCube x))

theorem total_cont (d : ℝ) : ContinuousAt (total d) center := by
  have t := fromCube_smooth.continuousAt_fderiv (by simp)
  have a := ContinuousLinearMap.continuous_det.continuousAt.comp t
  have b := (haarJac_smooth d 0).continuous.continuousAt.comp fromCube_smooth.continuousAt
  unfold total
  simp only [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.continuous_ofReal.continuousAt.comp (a.abs.mul b)

end KSVacuum.Atlas.ExponentialDensity
