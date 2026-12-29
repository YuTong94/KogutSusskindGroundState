import KSVacuum.HessianChartInterpolation
import KSVacuum.HessianChartStationaryJet

/-!
# Comparison of all parent derivatives of a single stationary coordinate
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Metric Real
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {x : E}
  {A B R t α : ℝ} {K : ℕ → ℝ} {r : ℕ}

variable {I : Type} [Fintype I] {F H : E → (I → ℝ) → ℝ} {L : ℝ} (i : I)
  (w : ∀ x, ‖x‖ ≤ R → BranchControl L F x K)
  (v : ∀ x, ‖x‖ ≤ R → BranchControl L H x K)

theorem projection_bound {f : E → I → ℝ} (q : ContDiffAt ℝ r f x) :
    ‖iteratedFDeriv ℝ r (fun y => f y i) x‖ ≤ ‖iteratedFDeriv ℝ r f x‖ := by
  let p : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change ‖iteratedFDeriv ℝ r (p ∘ f) x‖ ≤ _
  rw [p.iteratedFDeriv_comp_left q le_rfl]
  exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    (fun m => (norm_le_pi_norm _ i).trans ((iteratedFDeriv ℝ r f x).le_opNorm m))

include w v in
theorem branch_exterior (hr : 0 < R) (e : 0 ≤ α) (a : 0 ≤ A)
    (s : ∀ y, ‖y‖ ≤ R → |point L (F y) i - point L (H y) i| ≤ A * exp (-α)) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun y => point L (F y) i) 0 -
      iteratedFDeriv ℝ r (fun y => point L (H y) i) 0‖ ≤
        interpolated A R (fun j => 2 * K j) r * exp (-(α/2^r)) := by
  have h (y) (t : ‖y‖ ≤ R) (j : ℕ) := contDiffAt_pi.mp ((w y t).smooth.1 j) i
  have p (y) (t : ‖y‖ ≤ R) (j : ℕ) := contDiffAt_pi.mp ((v y t).smooth.1 j) i
  have t : ‖(0:E)‖ ≤ R := by rw [norm_zero]; exact hr.le
  rw [← iteratedFDeriv_sub_apply (h 0 t r) (p 0 t r)]
  refine interpolate (f := (fun y => point L (F y) i) - (fun y => point L (H y) i)) hr e a (fun y t j => (h y t j).sub (p y t j))
    (fun y t => by rw [Pi.sub_apply,Real.norm_eq_abs]; exact s y t) ?_ r
  intro y t j u
  rw [iteratedFDeriv_sub_apply (h y t j) (p y t j),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((projection_bound i ((w y t).smooth.1 j)).trans ((w y t).bound _ u))
    ((projection_bound i ((v y t).smooth.1 j)).trans ((v y t).bound _ u)))

end KSVacuum.Hessian.Coordinates
