import KSVacuum.LocalJetDeterminant

/-!
# Jacobi's formula for the real logarithm of the absolute determinant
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
open Matrix
variable [DecidableEq I] {Z : ℝ → Mat I} {D : Mat I}

theorem determinant_at_unit (e : (Z 0).det ≠ 0)
    (h : ∀ i j, HasDerivAt (fun t => Z t i j) (D i j) 0) :
    HasDerivAt (fun t => (Z t).det) ((Z 0).det * ((Z 0)⁻¹ * D).trace) 0 := by
  let P := (Z 0)⁻¹
  have u := isUnit_iff_ne_zero.mpr e
  have d (i j : I) : HasDerivAt (fun t => (P * Z t) i j) ((P * D) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (h k j).const_mul (P i k)
  have v := (determinant_at_one (Z := fun t => P * Z t) (Matrix.nonsing_inv_mul _ u)
    d).const_mul (Z 0).det
  have l (t : ℝ) : (Z 0).det * (P * Z t).det = (Z t).det := by
    rw [← Matrix.det_mul,← mul_assoc,Matrix.mul_nonsing_inv _ u,one_mul]
  simp only [l] at v
  exact v

theorem log_determinant (e : (Z 0).det ≠ 0)
    (h : ∀ i j, HasDerivAt (fun t => Z t i j) (D i j) 0) :
    HasDerivAt (fun t => log |(Z t).det|) ((Z 0)⁻¹ * D).trace 0 := by
  simpa only [log_abs,mul_div_cancel_left₀ _ e] using (determinant_at_unit e h).log e

omit [DecidableEq I] in
theorem through_axis (a : DifferentiableAt ℝ f x) (k : I) :
    HasDerivAt (fun t : ℝ => f (x + t • axis k)) (grad k f x) 0 := by
  have d : HasDerivAt (fun t : ℝ => x + t • axis k) (axis k) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis k)).const_add x
  have e : DifferentiableAt ℝ f (x + (0:ℝ) • axis k) := by simpa
  have l := e.hasFDerivAt.comp_hasDerivAt 0 d
  simp only [zero_smul,add_zero] at l
  exact l

def logD (H : (I → ℝ) → Mat I) (x : I → ℝ) := log |(H x).det|

theorem logD_smooth (e : (H x).det ≠ 0) (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x) :
    ContDiffAt ℝ ∞ (logD H) x := by
  unfold logD
  simp only [log_abs]
  exact (Atlas.det_smooth a).log e

theorem logD_grad (e : (H x).det ≠ 0) (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x)
    (k : I) :
    grad k (logD H) x = ((H x)⁻¹ * matrixGrad k H x).trace := by
  have v := through_axis ((logD_smooth e a).differentiableAt (by simp)) k
  have d := log_determinant (Z := fun t => H (x + t • axis k)) (D := matrixGrad k H x)
    (by simpa using e) (fun i j => through_axis ((a i j).differentiableAt (by simp)) k)
  simpa only [zero_smul,add_zero] using v.unique d

end KSVacuum.Hessian.Coordinates
