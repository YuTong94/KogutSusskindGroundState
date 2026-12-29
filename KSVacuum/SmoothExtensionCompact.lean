import KSVacuum.SmoothExtensionPotential

/-!
# Realizing every translated germ of the extended potential on a compact cube
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Radial

variable {I : Type} [Fintype I] {s : ℝ} (hs : 0 < s)
  (x y : Space I) (i : I) (a : Fin 3)
variable {W : Space I → ℝ} {B : ℝ}

def pin (s : ℝ) (x : Space I) : Space I := fun j =>
  if ‖sector j.1 x‖ ≤ 3*s then x j else 3*s

include hs

theorem pin_bound : pin s x ∈ closedBall 0 (3*s) := by
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3*s)).mpr
  rintro ⟨i,a⟩
  simp only [pin]
  split
  · rename_i h
    exact (norm_le_pi_norm (sector i x) a).trans h
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem pin_agrees {u : Space I} (h : ‖u‖ < s) :
    truncate s (x+u) = truncate s (pin s x + u) := by
  funext j
  obtain ⟨i,a⟩ := j
  have v := (sector_bound u i).trans_lt h
  simp only [truncate,map_add]
  by_cases b : ‖sector i x‖ ≤ 3*s
  · have e : sector i (pin s x) = sector i x := by
      ext l
      simp [sector_apply,pin,b]
    rw [e]
  have hi : 3*s ≤ ‖sector i (pin s x)‖ := by
    have d := norm_le_pi_norm (sector i (pin s x)) 0
    simp only [sector_apply,pin,ite_eq_right b,Real.norm_eq_abs] at d
    exact (le_abs_self _).trans d
  have est (z : Triple) (hz : 3*s ≤ ‖z‖) : 2*s ≤ ‖z + sector i u‖ := by
    have l := norm_sub_norm_le z (-(sector i u))
    rw [norm_neg,sub_neg_eq_add] at l
    linarith
  have u₁ := est _ (le_of_not_ge b)
  have u₂ := est _ hi
  rw [clip_large hs _ u₁,clip_large hs _ u₂]

theorem translate_germs (W : Space I → ℝ) :
    (fun u => (W ∘ truncate s) (x+u)) =ᶠ[𝓝 0]
    (fun u => (W ∘ truncate s) (pin s x+u)) := by
  filter_upwards [ball_mem_nhds (0 : Space I) hs] with u hu
  rw [mem_ball,dist_zero_right] at hu
  exact congrArg W (pin_agrees hs x hu)

theorem pinned_derivative (W : Space I → ℝ) (r : ℕ) :
    iteratedFDeriv ℝ r (W ∘ truncate s) x =
      iteratedFDeriv ℝ r (W ∘ truncate s) (pin s x) := by
  have p := ((translate_germs hs x W).iteratedFDeriv ℝ r).eq_of_nhds
  simpa only [iteratedFDeriv_comp_add_left,add_zero] using p

theorem bounded_all (W : Space I → ℝ) (h : ContDiff ℝ ∞ (W ∘ truncate s)) (r : ℕ) :
    ∃ B, ∀ x, ‖iteratedFDeriv ℝ r (W ∘ truncate s) x‖ ≤ B := by
  obtain ⟨B,p⟩ := (isCompact_closedBall (0 : Space I) (3*s)).exists_bound_of_continuousOn
    (h.continuous_iteratedFDeriv (m := r) (by simp)).continuousOn
  exact ⟨B,fun x => by rw [pinned_derivative hs x W r]; exact p _ (pin_bound hs x)⟩

end KSVacuum.Perturbed.Radial
