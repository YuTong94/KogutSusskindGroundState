import KSVacuum.Potential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A concrete C⁴ choice for the smoothed denominator

Use the degree-ten Bernstein polynomial for the positive part about the
midpoint of [0,1]. It joins the two affine pieces with matching derivatives.
The transition in the physical radius is [9/20,11/20].
-/

noncomputable section
open scoped Quaternion
open Filter Set Topology
namespace KSVacuum
namespace Smoothing

private theorem hasDeriv_posPow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^(n+2))
      (((n+2 : ℕ) : ℝ) * (max x 0)^(n+1)) x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [max_eq_right hn.le, zero_pow (by omega : n+1 ≠ 0), mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with t ht
    rw [max_eq_right (le_of_lt ht), zero_pow (by omega : n+2 ≠ 0)]
  · simp only [max_self, zero_pow (by omega : n+1 ≠ 0), mul_zero]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
      · intro t ht
        rw [max_eq_right (show t ≤ 0 from ht), zero_pow (by omega : n+2 ≠ 0)]
      · simp
    · have h := hasDerivAt_pow (n+2) (0 : ℝ)
      simp at h
      apply h.hasDerivWithinAt.congr
      · intro t ht
        rw [max_eq_left (show 0 ≤ t from ht)]
      · simp
  · rw [max_eq_left hp.le]
    apply (hasDerivAt_pow (n+2) x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with t ht
    rw [max_eq_left (le_of_lt ht)]

theorem contDiff_posPow (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ => (max t 0)^(n+1)) := by
  induction n with
  | zero => simpa using (continuous_id.max (continuous_const (y := (0 : ℝ))))
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDeriv_posPow n x).differentiableAt, by simp, ?_⟩
    have e : deriv (fun t : ℝ => (max t 0)^(n+2)) =
        fun x => ((n+2 : ℕ) : ℝ) * (max x 0)^(n+1) :=
      funext fun x => (hasDeriv_posPow n x).deriv
    rw [e]
    exact contDiff_const.mul ih

def factor (z : ℝ) : ℝ :=
  21*z*(1-z)^4 + 24*z^2*(1-z)^3 + 27/2*z^3*(1-z)^2 + 4*z^4*(1-z) + z^5/2

theorem factor_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 ≤ factor z := by
  have : 0 ≤ 1-z := sub_nonneg.mpr h1
  unfold factor
  positivity

/-- Polynomial on the transition region, linear at the right, zero at the left. -/
def ramp (z : ℝ) : ℝ :=
  (max z 0)^5 * factor z + (max (z-1) 0)^5 * factor (1-z)

theorem ramp_left {z : ℝ} (h : z ≤ 0) : ramp z = 0 := by
  rw [ramp, max_eq_right h, max_eq_right (by linarith : z-1 ≤ 0)]
  norm_num

theorem ramp_middle {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : ramp z = z^5 * factor z := by
  rw [ramp, max_eq_left h0, max_eq_right (sub_nonpos.mpr h1)]
  norm_num

theorem factor_symm (z : ℝ) :
    z^5 * factor z - (1-z)^5 * factor (1-z) = z - 1/2 := by
  unfold factor
  ring

theorem ramp_right {z : ℝ} (h : 1 ≤ z) : ramp z = z - 1/2 := by
  rw [ramp, max_eq_left (by linarith : 0 ≤ z), max_eq_left (sub_nonneg.mpr h),
    ← factor_symm z]
  ring

theorem ramp_bounds (z : ℝ) : 0 ≤ ramp z ∧ z - 1/2 ≤ ramp z := by
  rcases le_or_gt z 0 with h | h
  · rw [ramp_left h]
    constructor <;> linarith
  rcases le_or_gt 1 z with k | k
  · rw [ramp_right k]
    constructor <;> linarith
  rw [ramp_middle h.le k.le]
  have h' : 0 ≤ 1-z := by linarith
  exact ⟨mul_nonneg (by positivity) (factor_nonneg h.le k.le), by
    linarith [factor_symm z, mul_nonneg (pow_nonneg h' 5) (factor_nonneg h' (by linarith))]⟩

theorem ramp_contDiff : ContDiff ℝ 4 ramp := by
  have he : ContDiff ℝ 4 factor := by unfold factor; fun_prop
  have hp : ContDiff ℝ 4 (fun t : ℝ => (max t 0)^5) := contDiff_posPow 4
  exact (hp.mul he).add ((hp.comp (contDiff_id.sub contDiff_const)).mul
    (he.comp (contDiff_const.sub contDiff_id)))

def denom (t : ℝ) := 1/2 + ramp (10*t - 9/2)/10

theorem denom_ge (t : ℝ) : max (1/2) t ≤ denom t := by
  obtain ⟨a,b⟩ := ramp_bounds (10*t - 9/2)
  unfold denom
  exact max_le (by linarith) (by linarith)

theorem denom_pos (t : ℝ) : 0 < denom t :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) ((le_max_left _ _).trans (denom_ge t))

theorem denom_low {t : ℝ} (h : t ≤ 9/20) : denom t = 1/2 := by
  rw [denom, ramp_left (by linarith : 10*t - 9/2 ≤ 0)]
  ring

theorem denom_high {t : ℝ} (h : 11/20 ≤ t) : denom t = t := by
  rw [denom, ramp_right (by linarith : 1 ≤ 10*t - 9/2)]
  ring

def profile : Profile where
  denom := denom
  ge t _ := (le_max_right _ _).trans (denom_ge t)
  high _ h := denom_high (by linarith)

theorem denom_contDiff : ContDiff ℝ 4 denom := by
  have h := ramp_contDiff
  unfold denom
  fun_prop

theorem radial_contDiff : ContDiff ℝ 4 (fun q : ℍ => denom ‖q‖) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : q = 0
  · subst q
    apply (contDiffAt_const (c := (1/2 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.norm.eventually_lt
      (continuousAt_const (y := (9/20 : ℝ))) (by simp : ‖id (0 : ℍ)‖ < 9/20)] with a ha
    exact denom_low (le_of_lt ha)
  · exact denom_contDiff.contDiffAt.comp q (contDiffAt_id.norm ℝ h)

theorem normalize_eq (q straight : ℍ) :
    profile.normalize q straight = (denom ‖q‖)⁻¹ • q := by
  rw [Profile.normalize, show profile.denom = denom from rfl, ite_eq_right (denom_pos ‖q‖).ne']

theorem normalize_contDiff (s : ℍ → ℍ) :
    ContDiff ℝ 4 (fun q : ℍ => profile.normalize q (s q)) := by
  simp only [normalize_eq]
  exact (radial_contDiff.inv (fun q => (denom_pos ‖q‖).ne')).smul contDiff_id

end Smoothing
end KSVacuum
