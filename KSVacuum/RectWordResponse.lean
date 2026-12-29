import KSVacuum.RectWordCoefficients

/-!
# Averaging the selected reserved link gives exactly the paper's six-link operator
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open QuotientVolume.Star
variable {k : ℕ} (u : Six) (z : Sample k) (ε : Bool)

theorem mean_x (hk : 0 < k) :
    avg (fun w : Sample k => u (chosen (0,ε) w)) = spatialOut k u .x (signedPitch k ε) := by
  have e : k ≤ (signedPitch k ε).natAbs := by cases ε <;> simp [signedPitch]
  unfold spatialOut
  simp_rw [chosen_x u _ _ hk,path_x _ _ e]

theorem mean_y (hk : 0 < k) :
    avg (fun w : Sample k => u (chosen (1,ε) w)) = spatialOut k u .y (signedPitch k ε) := by
  have e : k ≤ (signedPitch k ε).natAbs := by cases ε <;> simp [signedPitch]
  unfold spatialOut
  simp_rw [chosen_y u _ _ hk,path_y _ _ e]

theorem mean_t (hk : 0 < k) :
    avg (fun w : Sample k => u (chosen (2,ε) w)) = timeOut k u (u (ports.symm (2,ε))) := by
  simp_rw [chosen_t]
  rw [avg_add,near_avg hk,avg_scale,joint,z_avg hk,temporal hk]
  ring

theorem chosen_response (hk : 0 < k) (p : Port) :
    avg (fun w : Sample k => u (chosen p w)) = response (k:ℝ)⁻¹ u (ports.symm p) := by
  rw [← averaged_star hk]
  obtain ⟨j,rfl⟩ := ports.surjective p
  rw [Equiv.symm_apply_apply]
  fin_cases j
  · exact mean_x u false hk
  · exact mean_x u true hk
  · exact mean_y u false hk
  · exact mean_y u true hk
  · exact mean_t u false hk
  exact mean_t u true hk

end KSVacuum.Haar.Forest.Rect
