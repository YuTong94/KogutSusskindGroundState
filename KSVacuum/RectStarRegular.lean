import KSVacuum.RectStarLogDet

/-!
# Uniform nondegeneracy on a neighborhood in path-coefficient space
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

structure Good (C : Coeff k) (Y : Angles) : Prop where
  large : ∀ j, 1/2 < ‖mean C Y j‖
  chart : ∀ j, ‖radial (mean C Y j) - 1‖ < Chart.width/4
  det_lower : ((k:ℝ)⁻¹)^24 / 2 < jac (recenter C Y)
  det_upper : jac (recenter C Y) < 2 * ((k:ℝ)⁻¹)^24
  smooth : ContDiffAt ℝ ω (Function.uncurry equation) (C,Y)
  log_smooth : ContDiffAt ℝ ω
    (fun z : Coeff k × Angles => Real.log |jac (recenter z.1 z.2)|) (C,Y)

theorem good_near (hk : 0 < k) :
    ∀ᶠ x : Coeff k × Angles in 𝓝 (1,0), Good x.1 x.2 := by
  have r : Tendsto (Function.uncurry (recenter (k := k))) (𝓝 (1,0)) (𝓝 1) := by
    simpa only [Function.uncurry,recenter_zero] using
      (recenter_smooth (k := k)).continuous.tendsto (1,0)
  have v : ∀ᶠ x : Coeff k × Angles in 𝓝 (1,0), ∀ j,
      1/2 < ‖mean x.1 x.2 j‖ ∧ ‖radial (mean x.1 x.2 j) - 1‖ < Chart.width/4 := by
    apply eventually_all.mpr
    intro j
    have h : Tendsto (fun x : Coeff k × Angles => mean x.1 x.2 j) (𝓝 (1,0)) (𝓝 1) := by
      simpa only [mean_flat j hk] using (mean_smooth (k := k) j).continuous.tendsto (1,0)
    exact (h.norm.eventually (lt_mem_nhds (by norm_num))).and
      (h.eventually (log_near.mono fun _ t => t.2))
  filter_upwards [r.eventually (near_jac hk),v,(system_smooth hk).eventually (by simp),
    (actual_log_jac hk).eventually (by simp)] with x d m h s
  exact ⟨fun j => (m j).1,fun j => (m j).2,d.1,d.2,h,s⟩

theorem Good.ne {C : Coeff k} {Y : Angles} (h : Good C Y) (j : Fin 6) :
    mean C Y j ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) (h.large j))

theorem Good.positive {C : Coeff k} {Y : Angles} (h : Good C Y) :
    0 < jac (recenter C Y) := lt_of_le_of_lt (by positivity) h.det_lower

theorem good_recenter_near (hk : 0 < k) :
    ∀ᶠ x : Coeff k × Angles in 𝓝 (1,0), ∀ᶠ Z in 𝓝 (0 : Angles),
      Good (recenter x.1 x.2) Z := by
  have h : Tendsto (fun y : (Coeff k × Angles) × Angles => (recenter y.1.1 y.1.2,y.2))
      (𝓝 ((1,0),0)) (𝓝 (1,0)) := by
    have t : Continuous (fun y : (Coeff k × Angles) × Angles => (recenter y.1.1 y.1.2,y.2)) :=
      (recenter_smooth.continuous.comp continuous_fst).prodMk continuous_snd
    simpa only [recenter_zero] using t.tendsto ((1,0),0)
  have v := h.eventually (good_near hk)
  rw [nhds_prod_eq] at v
  exact v.curry

end KSVacuum.Haar.Forest.Rect.StarBlock
