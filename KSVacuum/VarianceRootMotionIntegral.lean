import KSVacuum.VarianceRootMotion

/-!
# Averaging and propagating changes in matrix rows
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)

variable {A Y : ℝ → Mat I}

theorem applied_average (h : Hessian.Regular A) (x : I → ℝ) (i : I) :
    (Hessian.integral A *ᵥ x) i = ∫ t in (0:ℝ)..1, (A t *ᵥ x) i := by
  simp only [mulVec,dotProduct,Hessian.integral,Matrix.of_apply]
  rw [intervalIntegral.integral_finsetSum (f := fun j t => A t i j * x j)
    (fun j _ => ((h i j).mul (continuousOn_const (c := x j))).intervalIntegrable)]
  simp only [intervalIntegral.integral_mul_const]

namespace RowMotion

theorem integrate (h : Hessian.Regular A) (w : Hessian.Regular Y)
    (z : ∀ t ∈ Set.Icc (0:ℝ) 1, RowMotion G α a S B (A t) (Y t)) :
    RowMotion G α a S B (Hessian.integral A) (Hessian.integral Y) := by
  refine ⟨(z 0 ⟨le_rfl,zero_le_one⟩).nonneg,fun x i => ?_⟩
  rw [← Pi.sub_apply,← sub_mulVec,Hessian.integral_sub h w,
    applied_average (A := fun t => A t - Y t) (fun i j => (h i j).sub (w i j)),← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := B*‖x‖*depthWeight G α a S i) ?_)
  · simp
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [Real.norm_eq_abs,sub_mulVec,Pi.sub_apply]
  exact (z t ⟨ht.1.le,ht.2⟩).bound x i

include geo v q in
theorem of_entries (b : 0 ≤ B) (h : ∀ i j,
    |H i j - K i j| ≤ B * depthWeight G α a S i * attenuate G β i j) :
    RowMotion G α a S (B * price V (2*β) d) H K := by
  have m := price_nonneg v (mul_pos (by norm_num : (0:ℝ) < 2) q) d
  refine ⟨mul_nonneg b m,fun x i => ?_⟩
  have e : ∑ j, |(H-K) i j| ≤ B * depthWeight G α a S i * price V (2*β) d := by
    apply (sum_le_sum (fun j _ => h i j)).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg b depth_pos.le)
    have y := geo.shell v (mul_pos (by norm_num : (0:ℝ) < 2) q) i
    simp only [attenuate]
    rwa [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at y
  rw [← Pi.sub_apply,← sub_mulVec]
  apply (abs_sum_le_sum_abs _ _).trans
  have t := mul_le_mul_of_nonneg_right e (norm_nonneg x)
  rw [sum_mul] at t
  apply le_trans _ (t.trans_eq (by ring))
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
    (abs_nonneg _)

variable (h : RowMotion G α a S B H K)
include p q h

theorem product (w : RowMotion G α a S C P Q) (u : G.Bound β M P) (m : 0 ≤ M)
    (r : G.Bound γ L K) (e : α ≤ γ) (c : 0 ≤ L) :
    RowMotion G α a S (B*M+L*C) (H*P) (K*Q) :=
  (h.right q u m).trans (w.left p r e c)

theorem inverse [DecidableEq I] (d₀ : H.det ≠ 0) (d₁ : K.det ≠ 0)
    (u : G.Bound β M H⁻¹) (w : G.Bound β M K⁻¹) (e : α ≤ β) (m : 0 ≤ M) :
    RowMotion G α a S (M*B*M) H⁻¹ K⁻¹ := by
  have z := (h.symm.left p u e m).right q w m
  rwa [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d₀),one_mul,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d₁),mul_one] at z

end RowMotion

end KSVacuum.Perturbed.Variance.Roots
