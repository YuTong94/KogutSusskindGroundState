import KSVacuum.SmoothExtensionBounds

/-!
# One smooth cutoff per free link with bounds independent of the number of links
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Radial

abbrev Space (I : Type) := I × Fin 3 → ℝ
variable {I : Type} [Fintype I] {s : ℝ} (hs : 0 < s)
  (x y : Space I) (i : I) (a : Fin 3)

def sector (i : I) : Space I →L[ℝ] Triple :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (i,a)

def truncate (s : ℝ) (x : Space I) : Space I := fun j =>
  clip s (sector j.1 x) j.2

omit [Fintype I] in
theorem sector_apply : sector i x a = x (i,a) := rfl

theorem sector_bound : ‖sector i x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (i,j)

theorem sector_op : ‖sector i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact sector_bound z i

omit [Fintype I] in
theorem sector_truncate : sector i (truncate s x) = clip s (sector i x) := rfl

theorem truncate_smooth (s : ℝ) : ContDiff ℝ ∞ (truncate (I := I) s) := by
  apply contDiff_pi.mpr
  rintro ⟨i,a⟩
  exact contDiff_pi.mp ((smooth s).comp (sector i).contDiff) a

include hs

theorem truncate_id (h : ‖x‖ ≤ s/2) : truncate s x = x := by
  funext j
  rw [truncate,clip_small hs _ ((sector_bound x j.1).trans h)]
  rfl

theorem truncate_bound : ‖truncate s x‖ ≤ 2*s := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*s)).mpr
  rintro ⟨i,j⟩
  exact (norm_le_pi_norm (clip s (sector i x)) j).trans (clip_range hs _).le

theorem truncate_near (h : ‖x‖ < s/2) : truncate s =ᶠ[𝓝 x] id := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)]
  exact fun _ e => truncate_id hs _ (le_of_lt e)

end KSVacuum.Perturbed.Radial
