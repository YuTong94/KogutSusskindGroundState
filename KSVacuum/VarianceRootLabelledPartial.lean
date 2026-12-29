import KSVacuum.VarianceRootLabelledSlice
import KSVacuum.LocalJetJacobian

/-!
# Identification of the free-variable Jacobian and the free Hessian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {ρ : J → I} {H K : (A → ℝ) → Mat J}
variable {F Y : (A → ℝ) → J → ℝ}
open Matrix
variable [Fintype J] {Q : ((J ⊕ A) → ℝ) → J → ℝ}
variable {φ : ((J ⊕ A) → ℝ) → ℝ} {y : (J ⊕ A) → ℝ}
variable [DecidableEq J]

theorem jacobian_slice (h : DifferentiableAt ℝ Q y) :
    jacobianOn Sum.inl Q y = jacD (fun u => Q (Sum.elim u (y ∘ Sum.inr))) (y ∘ Sum.inl) := by
  have t : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by funext i; cases i <;> rfl
  have d : DifferentiableAt ℝ (fun u => Q (Sum.elim u (y ∘ Sum.inr))) (y ∘ Sum.inl) :=
    DifferentiableAt.comp (g := Q) (f := fun u => Sum.elim u (y ∘ Sum.inr)) _
      (by rw [t]; exact h) (free_slice_derivative _ _).differentiableAt
  ext i j
  rw [jacD_entry d]
  exact free_slice_grad (differentiableAt_pi.mp h i) j

theorem jacD_force {f : (J → ℝ) → ℝ} {z : J → ℝ} (h : ContDiffAt ℝ 2 f z) :
    jacD (force f) z = matrix f z := by
  ext i j
  rw [jacD_axis,(derivative_force h).fderiv,linear_apply]
  simp [mulVec,dotProduct,axis_at]

theorem Positioned.jacobian_slice {G : Hessian.Grid I}
    (h : Positioned G (Sum.elim ρ c) ρ α (n+1) B y Q) :
    KernelJet G (Sum.elim ρ c) ρ α n B y ∅
      (fun z => jacD (fun u => Q (Sum.elim u (z ∘ Sum.inr))) (z ∘ Sum.inl)) := by
  apply (h.jacobian Sum.inl (fun _ => rfl)).congr
  filter_upwards [((h.smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
    with z hz using (KSVacuum.Perturbed.Variance.Roots.jacobian_slice (hz.differentiableAt (by simp))).symm

end KSVacuum.Perturbed.Variance.Roots
