import KSVacuum.LocalJetMatrixProduct
import KSVacuum.MorsePencil

/-!
# Differentiating a matrix inverse in a prescribed free scalar direction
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
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}

def matrixGrad (k : I) (H : (I → ℝ) → Mat I) (x : I → ℝ) : Mat I :=
  Matrix.of fun i j => grad k (fun y => H y i j) x

theorem matrixGrad_product (a : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => K y i j) x) (k : I) :
    matrixGrad k (fun y => H y * K y) x = matrixGrad k H x * K x + H x * matrixGrad k K x := by
  ext i j
  have d := HasFDerivAt.fun_sum (u := univ) fun l _ =>
    (a i l).hasFDerivAt.mul (b l j).hasFDerivAt
  simp only [matrixGrad,Matrix.of_apply,grad,Matrix.mul_apply,Matrix.add_apply,← sum_add_distrib]
  simp only [Pi.mul_apply] at d
  rw [d.fderiv,_root_.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  change H x i l * (fderiv ℝ (fun y => K y l j) x) (axis k) +
    K x l j * (fderiv ℝ (fun y => H y i l) x) (axis k) = _
  ring

variable [DecidableEq I]

theorem matrixGrad_inverse_at
    (a : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => K y i j) x)
    (d : (fun y => H y * K y) =ᶠ[𝓝 x] fun _ => 1)
    (e : K x * H x = 1) (k : I) :
    matrixGrad k K x = -(K x * matrixGrad k H x * K x) := by
  have z : matrixGrad k (fun y => H y * K y) x = 0 := by
    ext i j
    have t : (fun y => (H y * K y) i j) =ᶠ[𝓝 x] (fun _ => (1 : Mat I) i j) :=
      d.mono fun y h => congrArg (fun A : Mat I => A i j) h
    simp only [matrixGrad,Matrix.of_apply,grad,t.fderiv_eq,fderiv_fun_const,
      Matrix.zero_apply]
    rfl
  rw [matrixGrad_product a b] at z
  have r := congrArg (fun q : Mat I => K x * q) z
  simp only [mul_add,← mul_assoc,e,one_mul,mul_zero] at r
  exact eq_neg_of_add_eq_zero_right r

omit [DecidableEq I] in
theorem eventually_differentiable (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x) :
    ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun z => H z i j) y := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [((a i j).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
    with y hy
  exact hy.differentiableAt (by simp)

theorem matrixGrad_inverse (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x)
    (e : (H x).det ≠ 0) (k : I) :
    matrixGrad k (fun y => (H y)⁻¹) =ᶠ[𝓝 x]
      fun y => -((H y)⁻¹ * matrixGrad k H y * (H y)⁻¹) := by
  have v := (Atlas.det_smooth a).continuousAt.eventually_ne e
  filter_upwards [v.eventually_nhds,eventually_differentiable a,
    eventually_differentiable (H := fun y => (H y)⁻¹) (inverse_entry_smooth a e)] with y h l r
  exact matrixGrad_inverse_at l r
    (h.mono fun z hz => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.self_of_nhds)) k

end KSVacuum.Hessian.Coordinates
