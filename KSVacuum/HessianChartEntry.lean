import KSVacuum.HessianChartDerivative
import KSVacuum.RectJetLine

/-!
# Labeled derivatives vanish when a retained variable is absent
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} {g : (I → ℝ) → ℝ} (j : Fin r → I)

def entry (f : (I → ℝ) → ℝ) (x : I → ℝ) (j : Fin r → I) :=
  iteratedFDeriv ℝ r f x (fun a => axis (j a))

theorem entry_le : |entry f x j| ≤ ‖iteratedFDeriv ℝ r f x‖ := by
  rw [entry,← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ r f x).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => axis_norm _))

theorem entry_add (h : ContDiffAt ℝ r f x) (p : ContDiffAt ℝ r g x) :
    entry (f + g) x j = entry f x j + entry g x j := by
  rw [entry,iteratedFDeriv_add_apply h p]
  rfl

def suppress (i : I) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  1 - (ContinuousLinearMap.proj i).smulRight (axis i)

omit [Fintype I] in
theorem suppress_axis (i : I) : suppress i (axis i) = 0 := by
  simp [suppress,axis_at]

omit [Fintype I] in
theorem suppress_other {i b : I} (p : b ≠ i) (x : I → ℝ) : suppress i x b = x b := by
  simp [suppress,axis_at,p]

theorem entry_zero (h : ContDiffAt ℝ r f x) (a : Fin r)
    (p : ∀ y z : I → ℝ, (∀ i, i ≠ j a → y i = z i) → f y = f z) :
    entry f x j = 0 := by
  let u := suppress (j a)
  let F := fun z => f (x + z)
  have t : ContDiffAt ℝ r F (u 0) := ContDiffAt.comp (g := f) (f := fun z => x + z) _
    (by simpa using h) (contDiffAt_const.add contDiffAt_id)
  have e : F = F ∘ u := by
    funext z
    exact p _ _ (fun i q => by simp only [Pi.add_apply,u,suppress_other q])
  have b : iteratedFDeriv ℝ r f x = iteratedFDeriv ℝ r (F ∘ u) 0 := by
    rw [← e]
    simp only [F,iteratedFDeriv_comp_add_left,add_zero]
  rw [entry,b,Haar.Forest.Rect.Jets.compose_right u t,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ContinuousMultilinearMap.map_coord_zero _ a (suppress_axis _)

end KSVacuum.Hessian.Coordinates
