import KSVacuum.VarianceRootPull

/-!
# At the chart origin each interaction is evaluated at the minimizer
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Perturbed.Radial
variable {I : Type} [Fintype I] [DecidableEq I] {x : Space I} {k n : ℕ}
  {G : Hessian.Grid (I × Fin 3)} {f : Space I → ℝ} {U : Fields (I × Fin 3)}
  {α β B C V c M L R D S : ℝ}
  (t : Well G α c M V R L k f) (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (p : 0 < β) (h : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
  (pairs : ∀ i j : I × Fin 3, i.1 = j.1 → G.d i j = 0)
variable {J : Type} {W : J → Fields (I × Fin 3)}

omit [DecidableEq I] in
theorem averaged_zero (R : ℝ) (f : Space I → ℝ) :
    averaged R f 0 = Coordinates.matrix f (Coordinates.point R f) := by
  ext i j
  simp only [averaged,Hessian.radial,Hessian.integral,Hessian.weighted,Matrix.of_apply,
    smul_zero,add_zero,Matrix.smul_apply,smul_eq_mul,intervalIntegral.integral_mul_const,
    weight_mass,one_mul]

include t hr hc

theorem inverse_at_zero :
    inverseField R f (truncate (clipRadius V α c M R k) 0) = 0 := by
  have z := t.clip_pos hr
  rw [truncate_id z 0 (by rw [norm_zero]; exact (half_pos z).le),inverseField]
  have e := back_eq (t.averaged_family.inverse (contractions hr.le hc).2).1
    (mem_closedBall_self (half_pos hr).le)
  rwa [Hessian.chart_zero] at e

theorem pull_zero (j : J ⊕ I) (r : ℕ) :
    pull V α c M R k f W j r 0 = branch R f W j r 0 := by
  rw [pull,Function.comp_apply,Function.comp_apply,inverse_at_zero t hr hc]

theorem pull_raw (j : J) (r : ℕ) :
    pull V α c M R k f W (.inl j) r 0 = W j r (Coordinates.point R f) := by
  rw [pull_zero t hr hc]
  simp only [branch,Sum.elim_inl,Coordinates.shifted,add_zero]

include h

include p in
omit hc in
theorem determinant_block_zero (i : I) :
    diagBlock R f i 0 = ∑ a : Fin 3, (1/2 : ℝ) *
      (cfc log (Coordinates.matrix f (Coordinates.point R f))) (i,a) (i,a) := by
  have m := mem_ball_self (x := (0:Space I)) (half_pos hr)
  have b : 0 ≤ 2*B := mul_nonneg (by norm_num) (h 0 (mem_closedBall_self hr.le)).pos
  have a := forward_test t.averaged_family (averaged_test t h) (half_pos p) b m
  have e := square_test t.averaged_family (averaged_test t h) (half_pos p) b m
  unfold diagBlock
  refine sum_congr rfl fun j _ => ?_
  rw [chart_entry_zero (a.smooth.differentiableAt (by simp))
    (fun i j => (e i j).smooth.differentiableAt (by simp)),averaged_zero]

include p in
theorem first_input (U : Fields (I × Fin 3)) :
    inputs V α c M R k f U 0 0 = U 0 (Coordinates.point R f) +
      (1/2 : ℝ) * (cfc log (Coordinates.matrix f (Coordinates.point R f))).trace := by
  rw [t.input_formula hr hc (fun _ hz => (h _ hz).smooth),Function.comp_apply,
    Function.comp_apply,inverse_at_zero t hr hc]
  simp only [source,ite_true,Coordinates.shifted,add_zero,log_at_center t hr p h,averaged_zero]

theorem higher_input (U : Fields (I × Fin 3)) (j : ℕ) (hj : j ≠ 0) :
    inputs V α c M R k f U j 0 = U j (Coordinates.point R f) := by
  rw [t.input_formula hr hc (fun _ hz => (h _ hz).smooth),Function.comp_apply,
    Function.comp_apply,inverse_at_zero t hr hc]
  simp only [source,ite_eq_right hj,Coordinates.shifted,add_zero]

end KSVacuum.Perturbed.Variance.Roots
