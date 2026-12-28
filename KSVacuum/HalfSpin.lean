import KSVacuum.Wave

/-!
# A single spin-1/2 matrix element along a link orbit
-/

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Quaternion
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} {hn : 0 < N} {i : Generator N}

def HalfSpin (hn : 0 < N) (i : Generator N) (w : Hilbert N) :=
  ∀ t : ℝ, orbit hn i w t = cos (t/2) • w + sin (t/2) • orbit hn i w π

theorem half_wave {f : C(Config N,ℂ)}
    (h : ∀ t U, f (shift hn i t U) =
      cos (t/2) • f U + sin (t/2) • f (shift hn i π U)) : HalfSpin hn i (wave N f) := by
  intro t
  apply Lp.ext
  filter_upwards [orbit_value hn i t f,orbit_value hn i π f,wave_value f,
    Lp.coeFn_add (cos (t/2) • wave N f) (sin (t/2) • orbit hn i (wave N f) π),
    Lp.coeFn_smul (cos (t/2)) (wave N f),
    Lp.coeFn_smul (sin (t/2)) (orbit hn i (wave N f) π)] with z ht hπ he ha hb hc
  rw [ht,ha,Pi.add_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,he,hπ]
  exact h t z

variable {w : Hilbert N}

theorem HalfSpin.derivative (h : HalfSpin hn i w) :
    HasDerivAt (orbit hn i w) ((1/2:ℝ) • orbit hn i w π) 0 := by
  have hd : HasDerivAt (fun t : ℝ => t/2) (1/2) 0 := (hasDerivAt_id' _).div_const _
  rw [show orbit hn i w = fun t => cos (t/2) • w + sin (t/2) • orbit hn i w π from funext h]
  simpa using! (hd.cos.smul_const w).add (hd.sin.smul_const (orbit hn i w π))

theorem HalfSpin.variation (h : HalfSpin hn i w) :
    ‖deriv (orbit hn i w) 0‖^2 = ‖w‖^2/4 := by
  rw [h.derivative.deriv,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),orbit,
    LinearIsometry.norm_map]
  ring

theorem HalfSpin.negative (h : HalfSpin hn i w) : orbit hn i w (2*π) = -w := by
  rw [h]
  simp

theorem HalfSpin.orthogonal (h : HalfSpin hn i w) : ⟪one N,w⟫_ℂ = 0 := by
  have a := (flow hn i (2*π)).inner_map_map (one N) w
  change ⟪orbit hn i (one N) (2*π),orbit hn i w (2*π)⟫_ℂ = _ at a
  rw [one_orbit,h.negative,inner_neg_right] at a
  exact neg_eq_self.mp a

theorem exp_half {a : ℍ} (ha : a.re = 0) (hu : ‖a‖ = 1) (t : ℝ) :
    NormedSpace.exp (t • ((1/2:ℝ) • a)) = cos (t/2) • (1:ℍ) + sin (t/2) • a := by
  rw [smul_smul,← div_eq_mul_one_div,Quaternion.exp_of_re_eq_zero _ (by simp [ha]),
    norm_smul,Real.norm_eq_abs,hu,mul_one,Real.cos_abs,smul_smul]
  have e : sin |t/2| / |t/2| * (t/2) = sin (t/2) := by
    rcases lt_trichotomy (t/2) 0 with h|h|h
    · rw [abs_of_neg h,sin_neg,neg_div_neg_eq,div_mul_cancel₀ _ h.ne]
    · simp [h]
    · rw [abs_of_pos h,div_mul_cancel₀ _ h.ne']
  rw [e,Algebra.smul_def (cos (t/2)),mul_one]
  rfl

end KSVacuum.Physical
