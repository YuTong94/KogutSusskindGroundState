import KSVacuum.MicroHeatConcentration
import KSVacuum.MicroHeatAverage
import KSVacuum.MicroHeatInflate

/-!
# Uniform concentration at zero time for single links and finite fields
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

theorem oneLink_concentrates : Concentrates probability oneLink := by
  refine ⟨fun h => oneLink_left h,fun h => oneLink_pos h,fun h => oneLink_mass h,
    8*(216*upperRatio),fun {t} ht hu p q => ?_⟩
  have d : dist p q ≤ geodesic p q := by linarith [(geodesic_chord p q).1,show 0 ≤ dist p q from dist_nonneg]
  refine (mul_le_mul_of_nonneg_right (d.trans (scalar_moment ht _))
    (oneLink_pos ht (by linarith) p q).le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (inflate_link ht hu p q)
    (by positivity : 0 ≤ 8*√t)).trans_eq (by ring)

variable {I : Type} [Fintype I]

theorem dist_displacement (P Q : LinkField I) : dist P Q ≤ displacement P Q := by
  apply (dist_pi_le_iff (displacement_nonneg P Q)).mpr
  intro i
  refine le_trans ?_ (single_le_sum (f := fun j => geodesic (P j) (Q j))
    (fun _ _ => (geodesic_bounds _ _).1) (mem_univ i))
  linarith [(geodesic_chord (P i) (Q i)).1,show 0 ≤ dist (P i) (Q i) from dist_nonneg]

theorem free_concentrates : Concentrates (lawField I) freeDensity := by
  refine ⟨fun h => field_left (free_continuous h),fun h => free_pos h,fun h => free_mass h,
    (Fintype.card I:ℝ)*8*inflation I,fun {t} ht hu P Q => ?_⟩
  exact (mul_le_mul_of_nonneg_right (dist_displacement P Q)
    (free_pos ht (by linarith) P Q).le).trans ((inflate_moment ht hu P Q).trans_eq (by ring))

theorem heatAverage_tendsto {f : GroupQ → ℝ} (hf : Continuous f) (p : GroupQ) :
    Tendsto (fun t => heatAverage t p f) (𝓝[>] (0:ℝ)) (𝓝 (f p)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : Continuous (Function.uncurry (fun _ : Unit => f)) := hf.comp continuous_snd
  filter_upwards [oneLink_concentrates.uniform h (half_pos hε)] with t ht
  rw [Real.dist_eq]
  exact (ht () p).trans_lt (half_lt_self hε)

end KSVacuum.Physical.PW.Micro
