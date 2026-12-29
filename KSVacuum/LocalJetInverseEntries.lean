import KSVacuum.LocalJetStability

/-!
# Exponential decay from maximum norm invertibility, without a symmetry condition
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
open Matrix Cube.Matrix
variable {P D : Mat I} {L M c : ℝ} (p : 0 < α) (m : 0 ≤ M)
  (q : G.Bound α M P) (b : 0 ≤ B) (a : ∀ y, ‖y‖ ≤ B * ‖P *ᵥ y‖)

def reweight (w y : I → ℝ) := fun i => exp (w i) * y i

theorem conjugate_action (P : Mat I) (w y : I → ℝ) :
    (P+perturb P w) *ᵥ reweight w y = reweight w (P *ᵥ y) := by
  have e : (fun i j => (P + perturb P w) i j) = conjugate P w := by
    ext i j
    simp only [Matrix.add_apply,perturb,Matrix.of_apply,conjugate]
    ring
  ext i
  change act (fun i j => (P + perturb P w) i j) (reweight w y) i = _
  rw [e]
  exact act_conjugate ..

omit [Fintype I] in
theorem reweight_axis (G : Grid I) (α : ℝ) (j : I) :
    reweight (radWeight G α j) (axis j) = axis j := by
  ext i
  by_cases e : i = j
  · subst i
    simp [reweight,radWeight,G.zero]
  simp [reweight,axis_at,e]

theorem unit_action (P : Mat I) (i j : I) : (P *ᵥ axis j) i = P i j := by
  simp [mulVec,dotProduct,axis_at]

include p m q b a in
theorem weighted_solution (y : I → ℝ) (j : I) (e : P *ᵥ y = axis j) (i : I) :
    |y i| ≤ 2*B * attenuate G (decay α (lowerRate B) M) i j := by
  let d := decay α (lowerRate B) M
  let w := radWeight G d j
  have l := stable b a (perturb_row p m q (lowerRate_bounds b).1 j) (reweight w y)
  rw [conjugate_action,e,reweight_axis] at l
  have v := (norm_le_pi_norm (reweight w y) i).trans (l.trans
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2*B) (axis_norm j)))
  rw [Real.norm_eq_abs,reweight,abs_mul,abs_of_pos (exp_pos _)] at v
  rw [attenuate,G.flip i j,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact v

include p m q b a in
theorem nonsymmetric_inverse [DecidableEq I] (d : P.det ≠ 0) (i j : I) :
    |P⁻¹ i j| ≤ 2*B * attenuate G (decay α (lowerRate B) M) i j := by
  have h : P *ᵥ P⁻¹ *ᵥ axis j = axis j := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d),one_mulVec]
  simpa only [unit_action] using weighted_solution p m q b a _ j h i

end KSVacuum.Hessian.Coordinates
