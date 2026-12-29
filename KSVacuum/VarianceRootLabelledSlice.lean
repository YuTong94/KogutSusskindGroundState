import KSVacuum.VarianceRootLabelledMap

/-!
# Differentiating with respect to a free field while the parent is held fixed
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

def freeAxisMap (J A : Type) [Fintype J] [Fintype A] :
    (J → ℝ) →L[ℝ] ((J ⊕ A) → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (fun j => ContinuousLinearMap.proj j) (fun _ => 0))

theorem freeAxisMap_axis (j : J) :
    freeAxisMap J A (axis j) = axis (.inl j) := by
  funext i
  cases i <;> simp [freeAxisMap,axis_at]

theorem free_slice_derivative (x : A → ℝ) (v : J → ℝ) :
    HasFDerivAt (fun u => Sum.elim u x) (freeAxisMap J A) v := by
  rw [show (fun u : J → ℝ => Sum.elim u x) = fun u => freeAxisMap J A u + Sum.elim (0 : J → ℝ) x by
    funext u i
    cases i <;> simp [freeAxisMap]]
  exact (freeAxisMap J A).hasFDerivAt.add_const _

theorem free_slice_grad (h : DifferentiableAt ℝ φ y) (j : J) :
    grad (Sum.inl j) φ y = grad j (fun u => φ (Sum.elim u (y ∘ Sum.inr))) (y ∘ Sum.inl) := by
  have t : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by funext i; cases i <;> rfl
  have u : HasFDerivAt φ (fderiv ℝ φ y) (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) := by
    rw [t]
    exact h.hasFDerivAt
  have d := u.comp (y ∘ Sum.inl) (free_slice_derivative (y ∘ Sum.inr) (y ∘ Sum.inl))
  rw [grad,grad]
  change _ = fderiv ℝ (φ ∘ fun u => Sum.elim u (y ∘ Sum.inr)) (y ∘ Sum.inl) _
  rw [d.fderiv,ContinuousLinearMap.comp_apply,freeAxisMap_axis]

theorem free_slice_germ (h : ContDiffAt ℝ ∞ φ y) (j : J) :
    grad (Sum.inl j) φ =ᶠ[𝓝 y] fun z =>
      grad j (fun u => φ (Sum.elim u (z ∘ Sum.inr))) (z ∘ Sum.inl) := by
  filter_upwards [((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
    with z hz using free_slice_grad (hz.differentiableAt (by simp)) j

theorem free_slice_matrix (h : ContDiffAt ℝ ∞ Q y) :
    jacobianOn Sum.inl Q y = jacobianOn id (fun u => Q (Sum.elim u (y ∘ Sum.inr))) (y ∘ Sum.inl) := by
  ext i j
  exact free_slice_grad ((contDiffAt_pi.mp h i).differentiableAt (by simp)) j

end KSVacuum.Perturbed.Variance.Roots
