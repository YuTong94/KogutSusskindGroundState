import KSVacuum.Clipping

/-!
# Approximating the zero set of a nonnegative Haar wave

The clipped deficits of n f stabilize pointwise to the indicator of
the zero set. Bounded convergence gives convergence in the L² norm.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} {hn : 0 < N} {j : Sector}

theorem bounded_convergence {v : ℕ → Hilbert N} {g : Config N → ℂ}
    (b : ∀ n, ∀ᵐ U ∂law N, ‖v n U‖ ≤ 1)
    (h : ∀ᵐ U ∂law N, Tendsto (fun n => v n U) atTop (𝓝 (g U))) :
    ∃ w : Hilbert N, ⇑w =ᵐ[law N] g ∧ Tendsto v atTop (𝓝 w) := by
  have bg : ∀ᵐ U ∂law N, ‖g U‖ ≤ 1 := by
    filter_upwards [h,ae_all_iff.mpr b] with U hu hb
    exact le_of_tendsto hu.norm (Eventually.of_forall hb)
  have hg : MemLp g 2 (law N) := MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (Lp.memLp (v n)).aestronglyMeasurable) h) 1 bg
  let w := hg.toLp g
  have e : ⇑w =ᵐ[law N] g := hg.coeFn_toLp
  let F (n : ℕ) (U : Config N) := ‖(v n - w) U‖^2
  have fb (n) : ∀ᵐ U ∂law N, ‖F n U‖ ≤ 4 := by
    filter_upwards [Lp.coeFn_sub (v n) w,b n,bg,e] with U a k l f
    unfold F
    rw [a,Pi.sub_apply,f,Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add k l)) 2).trans (by norm_num)
  have fl : ∀ᵐ U ∂law N, Tendsto (fun n => F n U) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [h,e,ae_all_iff.mpr (fun n => Lp.coeFn_sub (v n) w)] with U a k l
    simp only [F,l,Pi.sub_apply,k]
    simpa using ((a.sub_const (g U)).norm.pow 2)
  have t := tendsto_integral_of_dominated_convergence (μ := law N)
    (f := fun _ => (0:ℝ)) (F := F) (fun _ => (4:ℝ))
    (fun n => (amplitude_integrable _).aestronglyMeasurable)
    (integrable_const _) fb fl
  simp only [F,amplitude_mass,integral_zero] at t
  refine ⟨w,e,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using t.sqrt

def zeroTest (v : States hn j) (n : ℕ) := deficit ((n:ℂ) • v)

theorem Nonnegative.zeroTest_value {v : States hn j} (h : Nonnegative v) (n : ℕ) :
    ∀ᵐ U ∂law N, (zeroTest v n).val U = (max 0 (1-(n:ℝ)*‖v.val U‖):ℝ) := by
  have k := (h.scale n).deficit_value
  unfold zeroTest
  rw [Submodule.coe_smul_of_tower] at k
  filter_upwards [k,Lp.coeFn_smul (n:ℂ) v.val] with U e f
  rw [e,f,Pi.smul_apply,norm_smul,Complex.norm_natCast]

theorem Nonnegative.zeroTest_limit {v : States hn j} (h : Nonnegative v) :
    ∃ w : Hilbert N, (∀ᵐ U ∂law N, w U = if v.val U = 0 then 1 else 0) ∧
      Tendsto (fun n => (zeroTest v n).val) atTop (𝓝 w) := by
  apply bounded_convergence (g := fun U => if v.val U = 0 then 1 else 0)
  · intro n
    filter_upwards [h.zeroTest_value n] with U e
    rw [e,Complex.norm_real,Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  · filter_upwards [ae_all_iff.mpr h.zeroTest_value] with U e
    by_cases hv : v.val U = 0
    · simp [e,hv]
    apply tendsto_const_nhds.congr'
    have hp := norm_pos_iff.mpr hv
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/‖v.val U‖))] with n hn
    rw [e,ite_eq_right hv,max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hp).mp hn)),Complex.ofReal_zero]

end KSVacuum.Physical
