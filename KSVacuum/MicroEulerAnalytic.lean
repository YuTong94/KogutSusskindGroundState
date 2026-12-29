import KSVacuum.MicroEulerInverse

/-!
# Joint analyticity of the selected interior fixed point over real or complex parameters
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {𝕜 E P : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
  {r : ℝ} {x : E} {a : P} {T : P → E → E}

theorem branch_smooth {n : ℕ∞ω} (e : n ≠ 0) (w : ∀ᶠ p in 𝓝 a, Inside (T p) r)
    (s : ContDiffAt 𝕜 n (Function.uncurry T) (a,branch (T a) r)) :
    ContDiffAt 𝕜 n (fun p => branch (T p) r) a := by
  have b := w.self_of_nhds
  have d : ContDiffAt 𝕜 n (residual T) (a,branch (T a) r) := contDiffAt_snd.sub s
  have i := residual_invertible b b.interior (s.differentiableAt e)
  let g := d.implicitFunction e i
  have u : g a = branch (T a) r := d.implicitFunction_apply_self e i
  have h : ContDiffAt 𝕜 n g a := d.contDiffAt_implicitFunction e i
  have z : ∀ᶠ p in 𝓝 a, ‖g p‖ < r :=
    h.continuousAt.norm.eventually (gt_mem_nhds (by change ‖g a‖ < r; rw [u]; exact b.interior))
  have q : ∀ᶠ p in 𝓝 a, residual T (p,g p) = 0 := by
    have k : residual T (a,branch (T a) r) = 0 := sub_eq_zero.mpr b.spec.2.symm
    exact (d.eventually_apply_implicitFunction e i).mono fun _ y => y.trans k
  apply h.congr_of_eventuallyEq
  filter_upwards [w,z,q] with p hp zp qp
  exact hp.unique zp.le (sub_eq_zero.mp qp).symm

theorem analytic_branch (w : ∀ᶠ p in 𝓝 a, Inside (T p) r)
    (s : ContDiffAt 𝕜 ω (Function.uncurry T) (a,branch (T a) r)) :
    AnalyticAt 𝕜 (fun p => branch (T p) r) a :=
  (branch_smooth (by simp) w s).analyticAt

end KSVacuum.Physical.MicroEuler
