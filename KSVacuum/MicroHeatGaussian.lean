import KSVacuum.MicroHeatImageBounds

/-!
# Uniform Gaussian bounds, including both removable poles
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

theorem arc_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π/2) : x ≤ 2 * sin x := by
  have p : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  linarith only [(mul_le_mul_of_nonneg_right p hx).trans (mul_le_sin hx hu)]

variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu

theorem image_bounds {θ : ℝ} (e : 0 < θ) (h : θ < π) :
    sin θ / 2 * exp (-18*θ^2/t) ≤ (∑' n, imageTerm t θ n) ∧
    (∑' n, imageTerm t θ n) ≤ 32 * sin θ * exp (-θ^2/t) := by
  have y := sin_pos_of_pos_of_lt_pi e h
  rcases le_total θ (π/2) with u|u
  · obtain ⟨a,b⟩ := image_near ht hu e u
    constructor
    · refine le_trans ?_ a
      unfold oddGaussian
      rw [show θ*exp (-2*θ^2/t)/2 = θ/2*exp (-2*θ^2/t) by ring]
      exact mul_le_mul (by linarith only [sin_le e.le])
        (exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg θ]) ht.le))
        (exp_pos _).le (by positivity)
    unfold oddGaussian at b
    exact b.trans (mul_le_mul (by linarith only [arc_bound e.le u,y])
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg θ]) ht.le))
      (exp_pos _).le (by positivity))
  obtain ⟨a,b⟩ := image_far ht hu u h
  have c := sin_le (sub_nonneg.mpr h.le)
  have d := arc_bound (sub_nonneg.mpr h.le) (by linarith)
  rw [sin_pi_sub] at c d
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith only [c,y]) (exp_pos _).le) a,
    b.trans (mul_le_mul_of_nonneg_right (by linarith only [d]) (exp_pos _).le)⟩

theorem open_bounds {θ : ℝ} (e : 0 < θ) (h : θ < π) :
    amplitude t / 2 * exp (-18*θ^2/t) ≤ radialKernel t θ ∧
    radialKernel t θ ≤ 32 * amplitude t * exp (-θ^2/t) := by
  have y := sin_pos_of_pos_of_lt_pi e h
  obtain ⟨a,b⟩ := image_bounds ht hu e h
  constructor
  · apply le_of_mul_le_mul_left _ y
    rw [image_identity ht]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (amplitude_pos ht).le)
    ring
  apply le_of_mul_le_mul_left _ y
  rw [image_identity ht]
  exact (mul_le_mul_of_nonneg_left b (amplitude_pos ht).le).trans_eq (by ring)

/-- Continuity of the absolutely convergent spectral series removes both singularities. -/
theorem closed_bounds {θ : ℝ} (e : θ ∈ Set.Icc (0:ℝ) π) :
    amplitude t / 2 * exp (-18*θ^2/t) ≤ radialKernel t θ ∧
    radialKernel t θ ≤ 32 * amplitude t * exp (-θ^2/t) := by
  rw [← closure_Ioo pi_pos.ne] at e
  have c := radialKernel_continuous ht
  exact closure_minimal (s := Set.Ioo (0:ℝ) π)
    (t := {u | amplitude t / 2 * exp (-18*u^2/t) ≤ radialKernel t u} ∩
      {u | radialKernel t u ≤ 32 * amplitude t * exp (-u^2/t)})
    (fun _ h => open_bounds ht hu h.1 h.2)
    ((isClosed_le (by fun_prop) c).inter (isClosed_le c (by fun_prop))) e

end KSVacuum.Physical.PW.Micro
