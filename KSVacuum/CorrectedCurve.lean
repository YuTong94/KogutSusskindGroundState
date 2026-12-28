import KSVacuum.PinLipschitz
import KSVacuum.TreeMap
import KSVacuum.PhysicalGradient

/-!
# Removing gauge velocities before an arbitrary tail of reductions

Actual time-dependent gauge transformations realize the corrected
velocity. Gauge invariance then permits the global Lipschitz estimate
even if some later blocked links leave the unit sphere.
-/

noncomputable section
open scoped Quaternion
open Filter Topology NormedSpace
namespace KSVacuum

def correction (φ : Frame) (t : ℝ) : Frame := fun v => exp (t • (-φ v))

@[simp] theorem correction_zero (φ : Frame) (v : Site) : correction φ 0 v = 1 := by
  simp [correction]

theorem correction_periodic {N : ℕ} {φ : Frame} (h : GaugeRate N φ) (t : ℝ) :
    Periodic N (correction φ t) := by
  intro v i
  simp only [correction, h.periodic v i]

theorem correction_frame {N : ℕ} {φ : Frame} (h : GaugeRate N φ) (t : ℝ) :
    IsFrame (correction φ t) := by
  intro v
  exact angular_exp_norm (by simp [Quaternion.star_eq_neg.mp (h.skew v)]) _

theorem correction_deriv (φ : Frame) (v : Site) :
    HasDerivAt (fun t => correction φ t v) (-φ v) 0 := by
  simpa [correction] using hasDerivAt_exp_smul_const (-φ v) (0:ℝ)

def corrected (U : Curve) (φ : Frame) : Curve := fun t => gauge (correction φ t) (U t)

@[simp] theorem corrected_zero (U : Curve) (φ : Frame) : corrected U φ 0 = U 0 := by
  funext v i
  simp [corrected, gauge, twist]

theorem local_speed {f : Path} {d : ℍ} (h : HasDerivAt f d 0) {R : ℝ} (hr : ‖d‖ < R) :
    ∀ᶠ t in 𝓝 (0:ℝ), ‖f t - f 0‖ ≤ R * ‖t‖ := by
  have e := h.tendsto_slope_zero.norm.eventually (gt_mem_nhds hr)
  rw [eventually_nhdsWithin_iff] at e
  filter_upwards [e] with t ht
  by_cases hz : t = 0
  · simp [hz]
  have k := ht hz
  simp only [zero_add, norm_smul, norm_inv] at k
  rw [inv_mul_lt_iff₀ (norm_pos_iff.mpr hz), mul_comm] at k
  exact k.le

namespace Moving
variable {N M : ℕ} {U : Curve} {φ : Frame} (hu : Moving N U) (hg : GaugeRate N φ)
include hu hg

theorem corrected_deriv (v : Site) (i : Axis) :
    HasDerivAt (fun t => corrected U φ t v i) (tangent U φ v i) 0 := by
  let w := move v i 1
  have h := correction_deriv φ w
  have e : HasDerivAt (fun t => star (correction φ t w)) (φ w) 0 := by
    have f := reversal.hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt _ (star (-φ w)) _ at f
    rw [star_neg, hg.skew, neg_neg] at f
    exact f
  have k := ((correction_deriv φ v).fun_mul (hu.link v i).diff.hasDerivAt).fun_mul e
  simp only [correction_zero, star_one, one_mul, mul_one, neg_mul] at k
  unfold tangent velocity
  rw [show deriv (fun t => U t v i) 0 - (φ v * U 0 v i - U 0 v i * φ (move v i 1)) =
    -(φ v * U 0 v i) + deriv (fun t => U t v i) 0 + U 0 v i * φ w by unfold w; abel]
  exact k

theorem corrected_near (hn : 0 < N) {R : ℝ} (hr : Real.sqrt (energy N (tangent U φ)) < R) :
    ∀ᶠ t in 𝓝 (0:ℝ), Near (corrected U φ t) (U 0) (R * ‖t‖) := by
  have e : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : Sites N, ∀ i : Axis,
      ‖U t (liftSite v) i‖ = 1 ∧
      ‖corrected U φ t (liftSite v) i - U 0 (liftSite v) i‖ ≤ R * ‖t‖ := by
    rw [eventually_all]
    intro v
    rw [eventually_all]
    intro i
    have h : ‖tangent U φ (liftSite v) i‖ < R :=
      (Linear.pointwise_bound hn (hu.tangent_periodic hg) _ _).trans_lt hr
    have k := local_speed (hu.corrected_deriv hg _ _) h
    rw [corrected_zero] at k
    exact (hu.link _ _).sphere.and k
  filter_upwards [e] with t ht
  have b : Unitary (U t) := by
    intro v i
    rw [← (hu.periodic t).restrict hn v]
    exact (ht _ i).1
  refine ⟨(gauge_unitary (correction_frame hg t) b).ball, hu.unitary.ball, ?_⟩
  intro v i
  have cp : Periodic N (corrected U φ t) := periodic_gauge (correction_periodic hg t) (hu.periodic t)
  rw [← cp.restrict hn v, ← (hu.periodic 0).restrict hn v]
  exact (ht _ i).2

theorem crude_deriv (hn : 0 < N) {r : Plan N M} (hr : r.Large) :
    (deriv (fun t => r.pin Smoothing.profile (U t)) 0)^2 ≤
      256 * (N:ℝ)^4 * energy N (tangent U φ) := by
  let L := 16 * (N:ℝ)^2
  let B := Real.sqrt (energy N (tangent U φ))
  have h (R : ℝ) (hR : B < R) :
      ‖deriv (fun t => r.pin Smoothing.profile (U t)) 0‖ ≤ L * R := by
    have hr' : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
    apply norm_deriv_le_of_lip' (by unfold L; positivity)
    filter_upwards [hu.corrected_near hg hn hR] with t ht
    rw [Real.norm_eq_abs, sub_zero, mul_assoc]
    have e := ht.pin_large hn hr
    rw [corrected, r.pin_gauge _ (correction_frame hg t) (correction_periodic hg t)] at e
    exact e
  have b := ge_of_tendsto (tendsto_const_nhds.mul (tendsto_id.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] B ≤ 𝓝 B)) :
    Tendsto (fun R => L*R) (𝓝[>] B) (𝓝 (L*B))) (eventually_mem_nhdsWithin.mono h)
  have k := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, show B^2 = energy N (tangent U φ) from
    Real.sq_sqrt (energy_nonneg _ _)] at k
  unfold L at k
  linarith

end Moving
end KSVacuum
