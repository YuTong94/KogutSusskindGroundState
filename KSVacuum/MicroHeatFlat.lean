import KSVacuum.MicroHeatNearRatio
import KSVacuum.MicroHeatVariable

/-!
# Removal of the apparent singularity in the Gaussian-to-heat ratio
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

theorem flatRatio_tendsto {A : Type} {l : Filter A} {t : A → ℝ} {q : A → GroupQ} {p : GroupQ}
    (ht : Tendsto t l (𝓝[>] 0)) (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => flatRatio (t i) p (q i)) l (𝓝 1) := by
  have t0 : Tendsto t l (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have d : Tendsto (fun i => geodesic p (q i)) l (𝓝 0) := by
    have v := ((continuous_first geodesic_continuous p).tendsto p).comp hq
    rw [geodesic_self] at v
    exact v
  have e : ∀ᶠ i in l, exp (-(t i/8)) * sinc (geodesic p (q i)/2) ≤ flatRatio (t i) p (q i)
      ∧ flatRatio (t i) p (q i) ≤ 1/(1-16*t i) := by
    filter_upwards [ht.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/32)),
      d.eventually (gt_mem_nhds pi_pos)] with i a b
    exact flatRatio_bounds a.1 a.2.le (le_of_lt b)
  have u : Tendsto (fun i => exp (-(t i/8))) l (𝓝 1) := by
    simpa using (t0.div_const 8).neg.rexp
  have v : Tendsto (fun i => sinc (geodesic p (q i)/2)) l (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_sinc.tendsto _).comp (d.div_const 2)
  have w : Tendsto (fun i => 1/(1-16*t i)) l (𝓝 1) := by
    simpa only [mul_zero,sub_zero,div_one] using! (tendsto_const_nhds (x := (1:ℝ))).div
      ((t0.const_mul 16).const_sub 1) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [mul_one] using u.mul v) w (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)

theorem flatRatio_two {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/32)
    {p q : GroupQ} (h : geodesic p q ≤ π) : |flatRatio t p q| ≤ 2 := by
  have m : 0 ≤ flatRatio t p q := by
    have d := oneLink_pos ht (by linarith) p q
    have b := heatScale_pos ht
    unfold flatRatio flatRadial
    positivity
  rw [abs_of_nonneg m]
  exact (flatRatio_bounds ht hu h).2.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))

end KSVacuum.Physical.PW.Micro
