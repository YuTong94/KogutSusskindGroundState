import KSVacuum.MicroTransportTube

/-!
# Differentiating a nonlinear map on a compact family in the uniform norm
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {T E F : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {p : C(T,E)} {f : E → F}
theorem onPaths_deriv (h : ∀ t, ContDiffAt ℂ 1 f (p t)) :
    HasFDerivAt (onPaths f) (sectionL (onPaths (fderiv ℂ f) p)) p := by
  have d : ∀ t, ContinuousAt (fderiv ℂ f) (p t) :=
    fun t => ((h t).fderiv_right (m := 0) (by simp)).continuousAt
  have k := paths_eventually (p := p) (P := fun x => ContDiffAt ℂ 1 f x)
    (fun t => (h t).eventually (by simp))
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε b
  have s : ∀ᶠ q in 𝓝 p, ∀ t,
      ‖f (q t) - f (p t) - fderiv ℂ f (p t) (q t-p t)‖ ≤ ε * ‖q t-p t‖ := by
    apply tube_eventually
    intro t
    have c : Continuous (fun u : C(T,E) × T => (u.1 u.2,p u.2)) := by fun_prop
    have j := (c.continuousAt (x := (p,t))).eventually (linearization (h t) b)
    exact j
  filter_upwards [s,k] with q hq g
  refine (ContinuousMap.norm_le _ (mul_nonneg b.le (norm_nonneg (q-p)))).mpr fun t => ?_
  simp only [_root_.sub_apply,sectionL_apply,onPaths_val d,
    onPaths_val (fun i => (g i).continuousAt),onPaths_val (fun i => (h i).continuousAt)]
  exact (hq t).trans (mul_le_mul_of_nonneg_left ((q-p).norm_coe_le_norm t) b.le)

theorem onPaths_finite (n : ℕ) (h : ∀ t, ContDiffAt ℂ ∞ f (p t)) :
    ContDiffAt ℂ n (onPaths f) p := by
  induction n generalizing F with
  | zero =>
    refine contDiffAt_zero.mpr ⟨{q | ∀ t, ContDiffAt ℂ 1 f (q t)},?_,
      fun q hq => (onPaths_deriv hq).continuousAt.continuousWithinAt⟩
    exact paths_eventually (p := p) (P := fun x => ContDiffAt ℂ 1 f x)
      fun t => ((h t).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun q => sectionL (onPaths (fderiv ℂ f) q),?_,?_⟩
    · refine ⟨{q | ∀ t, ContDiffAt ℂ 1 f (q t)},?_,fun q hq => onPaths_deriv hq⟩
      exact paths_eventually (p := p) (P := fun x => ContDiffAt ℂ 1 f x)
        fun t => ((h t).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    exact sectionL.contDiff.contDiffAt.comp p
      (ih (f := fderiv ℂ f) fun t => (h t).fderiv_right (by simp))

theorem onPaths_smooth (h : ∀ t, ContDiffAt ℂ ∞ f (p t)) :
    ContDiffAt ℂ ∞ (onPaths f) p :=
  contDiffAt_infty.mpr fun n => onPaths_finite n h

end KSVacuum.Physical.MicroEuler
