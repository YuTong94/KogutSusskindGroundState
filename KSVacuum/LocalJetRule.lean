import KSVacuum.LocalJetRestore

/-!
# The first derivative of a composition as an equality of germs
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)

theorem grad_chain_at (a : DifferentiableAt ℝ f (F x)) (b : DifferentiableAt ℝ F x)
    (j : I) : grad j (f ∘ F) x =
      ∑ i, grad i f (F x)*grad j (fun y => F y i) x := by
  rw [grad,(a.hasFDerivAt.comp x b.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    ← linear_sum]
  apply sum_congr rfl
  intro i _
  have d := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt.comp x
    b.hasFDerivAt
  have e : fderiv ℝ (fun y => F y i) x =
      (ContinuousLinearMap.proj i).comp (fderiv ℝ F x) := d.fderiv
  rw [grad,grad,e]
  rfl

theorem grad_chain (a : ContDiffAt ℝ ∞ f (F x)) (b : ContDiffAt ℝ ∞ F x)
    (j : I) : grad j (f ∘ F) =ᶠ[𝓝 x]
      fun y => ∑ i, grad i f (F y)*grad j (fun z => F z i) y := by
  have e : (1:WithTop ℕ∞) ≤ ∞ := by simp
  filter_upwards [b.continuousAt.eventually ((a.of_le e).eventually (by simp)),
    (b.of_le e).eventually (by simp)] with z v u
  exact grad_chain_at (v.differentiableAt (by simp)) (u.differentiableAt (by simp)) j

end KSVacuum.Hessian.Coordinates
