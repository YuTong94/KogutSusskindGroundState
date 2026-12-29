import KSVacuum.RectWordEquivariance
import KSVacuum.RectWordResponse
import KSVacuum.HaarCoordinates

/-!
# Analytic logarithmic coordinates on nonvanishing quaternion averages near one
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}

def radial (q : Q) := ‖q‖⁻¹ • q
def localLog (q : Q) : Color := fun c => tangentCoord c (Chart.raw (radial q))

@[simp] theorem radial_one : radial 1 = 1 := by simp [radial]

@[simp] theorem log_one : localLog 1 = 0 := by
  funext c
  simp [localLog,tangentCoord]

theorem radial_smooth {q : Q} (hq : q ≠ 0) : ContDiffAt ℝ ω radial q :=
  ((contDiffAt_id.norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul contDiffAt_id

theorem log_smooth : ContDiffAt ℝ ω localLog 1 := by
  have t := radial_smooth (q := 1) one_ne_zero
  have h : ContDiffAt ℝ ω Chart.raw (radial 1) := by rw [radial_one]; exact Chart.raw_smooth
  exact contDiffAt_pi.mpr fun i => contDiffAt_const.mul
    (contDiffAt_const.inner ℝ (h.comp _ t))

theorem log_value {q : Q} (hq : q ≠ 0) (w : GroupQ)
    (h : ‖radial q - 1‖ < Chart.width / 4) : localLog q = angle (normalize q w) := by
  have e : (normalize q w : Q) = radial q := by
    change reprQ (normalize q w) = _
    rw [normalize_repr,ite_eq_right (norm_ne_zero_iff.mpr hq)]
    rfl
  funext i
  change tangentCoord _ _ = tangentCoord _ (logQ (normalize q w : Q))
  rw [e,logQ_inside h]

theorem radial_rotate (a : Color) : radial (exp (embed a)) = exp (embed a) := by
  have h := unit_norm (rotate a)
  rw [rotate_val] at h
  simp [radial,h]

theorem log_exp :
    (fun a => localLog (exp (embed a))) =ᶠ[𝓝 (0 : Color)] id := by
  have h : Tendsto embed (𝓝 0) (𝓝 0) := by simpa using embed.continuous.tendsto 0
  filter_upwards [h.eventually Chart.left] with a ha
  funext i
  simp only [localLog,radial_rotate,ha,embed_coord,id_eq]

end KSVacuum.Haar.Forest.Rect.StarBlock
