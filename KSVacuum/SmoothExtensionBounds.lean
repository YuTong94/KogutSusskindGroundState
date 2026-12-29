import KSVacuum.SmoothExtensionTriple

/-!
# Rotation covariance and global bounds for every derivative of the radial function
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Radial

variable {s : ℝ} (hs : 0 < s) (x y : Triple) (r : ℕ)

theorem covariant (A : Triple →ₗ[ℝ] Triple) (h : ∀ x, lengthSq (A x) = lengthSq x) :
    clip s (A x) = A (clip s x) := by
  rw [clip,clip,map_smul,cutoff,cutoff,h]

include hs

theorem clip_length : lengthSq (clip s x) < (2*s)^2 := by
  rcases lt_or_ge (lengthSq x) (4*s^2) with b|b
  · have h : lengthSq (clip s x) = (cutoff s x)^2 * lengthSq x := by
      simp only [clip,lengthSq,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
    rw [h]
    have u : (cutoff s x)^2 ≤ 1 :=
      pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _)
    have q : 0 ≤ lengthSq x := (sq_nonneg _).trans (sq_bounds x).1
    exact (mul_le_of_le_one_left q u).trans_lt (by linarith)
  rw [clip_outside hs x b]
  simp [lengthSq]
  positivity

theorem exterior (h : 2*s < ‖x‖) : clip s =ᶠ[𝓝 x] (fun _ => (0 : Triple)) := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)]
  exact fun y hy => clip_large hs y (le_of_lt hy)

theorem bounded_derivative : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x, ‖iteratedFDeriv ℝ r (clip s) x‖ ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0 : Triple) (2*s)).exists_bound_of_continuousOn
    ((smooth s).continuous_iteratedFDeriv (m := r) (by simp)).continuousOn
  refine ⟨max (2*s) C,by positivity,fun v => ?_⟩
  rcases le_or_gt ‖v‖ (2*s) with p|p
  · exact (h v (by simpa using p)).trans (le_max_right _ _)
  cases r with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (clip_range hs v).le.trans (le_max_left _ _)
  | succ r =>
    rw [((exterior hs v p).iteratedFDeriv ℝ (r+1)).eq_of_nhds,iteratedFDeriv_succ_const,
      Pi.zero_apply,norm_zero]
    positivity

theorem clip_lipschitz : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y, dist (clip s x) (clip s y) ≤ C*dist x y := by
  obtain ⟨C,u,h⟩ := bounded_derivative hs 1
  refine ⟨C,u,fun x y => ?_⟩
  simp only [norm_iteratedFDeriv_one] at h
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact (convex_univ : Convex ℝ (Set.univ : Set Triple)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (smooth s).differentiable (by simp) z) (fun z _ => h z)
    (Set.mem_univ y) (Set.mem_univ x)

end KSVacuum.Perturbed.Radial
