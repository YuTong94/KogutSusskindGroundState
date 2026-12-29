import KSVacuum.VarianceRootLabelledMatrix
import KSVacuum.MorsePencil

/-!
# Inversion differentiated along an arbitrary mixed coordinate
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
variable [Fintype J]

theorem partialMatrix_product (a : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => K y i j) x) (k : A) :
    partialMatrix k (fun y => H y * K y) x = partialMatrix k H x * K x + H x * partialMatrix k K x := by
  ext i j
  have d := HasFDerivAt.fun_sum (u := univ) fun l _ =>
    (a i l).hasFDerivAt.mul (b l j).hasFDerivAt
  simp only [partialMatrix,Matrix.of_apply,grad,Matrix.mul_apply,Matrix.add_apply,← sum_add_distrib]
  simp only [Pi.mul_apply] at d
  rw [d.fderiv,_root_.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  change H x i l * (fderiv ℝ (fun y => K y l j) x) (axis k) +
    K x l j * (fderiv ℝ (fun y => H y i l) x) (axis k) = _
  ring

variable [DecidableEq J]

theorem partialMatrix_inverse_at
    (a : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => K y i j) x)
    (d : (fun y => H y * K y) =ᶠ[𝓝 x] fun _ => 1)
    (e : K x * H x = 1) (k : A) :
    partialMatrix k K x = -(K x * partialMatrix k H x * K x) := by
  have z : partialMatrix k (fun y => H y * K y) x = 0 := by
    ext i j
    have t : (fun y => (H y * K y) i j) =ᶠ[𝓝 x] (fun _ => (1 : Mat J) i j) :=
      d.mono fun y h => congrArg (fun A : Mat J => A i j) h
    simp only [partialMatrix,Matrix.of_apply,grad,t.fderiv_eq,fderiv_fun_const,
      Matrix.zero_apply]
    rfl
  rw [partialMatrix_product a b] at z
  have r := congrArg (fun q : Mat J => K x * q) z
  simp only [mul_add,← mul_assoc,e,one_mul,mul_zero] at r
  exact eq_neg_of_add_eq_zero_right r

omit [DecidableEq J] in
theorem eventually_entry_diff (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x) :
    ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun z => H z i j) y := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [((a i j).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
    with y hy
  exact hy.differentiableAt (by simp)

theorem partialMatrix_inverse (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x)
    (e : (H x).det ≠ 0) (k : A) :
    partialMatrix k (fun y => (H y)⁻¹) =ᶠ[𝓝 x]
      fun y => -((H y)⁻¹ * partialMatrix k H y * (H y)⁻¹) := by
  have v := (Atlas.det_smooth a).continuousAt.eventually_ne e
  filter_upwards [v.eventually_nhds,eventually_entry_diff a,
    eventually_entry_diff (H := fun y => (H y)⁻¹) (inverse_entry_smooth a e)] with y h l r
  exact partialMatrix_inverse_at l r
    (h.mono fun z hz => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.self_of_nhds)) k

end KSVacuum.Perturbed.Variance.Roots
