import KSVacuum.RectStarChart

/-!
# Normalization and logarithm recover the three half-angle tangent coordinates
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}

def unpack : Q →L[ℝ] Color := fderiv ℝ localLog 1

theorem log_deriv : HasFDerivAt localLog unpack 1 :=
  (log_smooth.differentiableAt (by simp)).hasFDerivAt

theorem exp_tangent : HasFDerivAt (fun a => exp (embed a)) embed 0 := by
  have h : HasFDerivAt exp (1 : Q →L[ℝ] Q) (embed 0) := by
    rw [map_zero]
    exact Chart.diff.hasFDerivAt
  exact h.comp _ embed.hasFDerivAt

theorem unpack_embed (a : Color) : unpack (embed a) = a := by
  have e : HasFDerivAt localLog unpack (exp (embed 0)) := by
    rw [map_zero,exp_zero]
    exact log_deriv
  have h := (e.comp (f := fun a => exp (embed a)) 0 exp_tangent).congr_of_eventuallyEq log_exp.symm
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id (𝕜 := ℝ) 0)) a

theorem log_near : ∀ᶠ q : Q in 𝓝 1, q ≠ 0 ∧ ‖radial q - 1‖ < Chart.width / 4 := by
  have h := (radial_smooth (q := 1) one_ne_zero).continuousAt
  have t : ContinuousAt (fun x : Q => ‖radial x - 1‖) 1 :=
    (h.sub continuousAt_const).norm
  exact (eventually_ne_nhds one_ne_zero).and
    (t.eventually (gt_mem_nhds (by simp [Chart.width_pos])))

theorem local_equation {q : Q} (hq : q ≠ 0) (w : GroupQ)
    (h : ‖radial q - 1‖ < Chart.width / 4) : localLog q = 0 ↔ normalize q w = 1 := by
  rw [log_value hq w h]
  refine ⟨fun e => ?_, by intro e; rw [e,angle_one]⟩
  have t : (normalize q w : Q) = radial q := by
    change reprQ (normalize q w) = _
    rw [normalize_repr,ite_eq_right (norm_ne_zero_iff.mpr hq)]
    rfl
  have b := rotate_angle (p := normalize q w) (by rwa [gap,t])
  rw [e,rotate_zero] at b
  exact b.symm

end KSVacuum.Haar.Forest.Rect.StarBlock
