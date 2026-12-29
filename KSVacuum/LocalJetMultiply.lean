import KSVacuum.LocalJetRoot

/-!
# Spatial derivative bounds for applying a localized matrix field to a vector field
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

omit [Fintype I] in
theorem coordinate_grad (i j : I) : grad j (fun y : I → ℝ => y i) = fun _ => axis j i := by
  let q := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  ext y
  change fderiv ℝ q y _ = _
  rw [q.hasFDerivAt.fderiv]
  rfl

include p in
theorem coordinate_test {R : ℝ} (a : ‖x‖ ≤ R) (n : ℕ) :
    VectorTest G α n (R+1) x id := by
  have t := le_trans (norm_nonneg _) a
  intro i
  have m : |x i| ≤ R+1 := (Real.norm_eq_abs _ ▸ norm_le_pi_norm x i :
    |x i| ≤ ‖x‖).trans (by linarith)
  apply Test.mono (n := n+1) _ (Nat.le_succ n)
  apply Test.assemble (contDiffAt_apply ℝ (fun _ : I => ℝ) i x) m p.le
  intro j
  rw [coordinate_grad]
  apply Test.constant _ fun _ => (exp_pos _).le
  rw [axis_at]
  by_cases d : i = j
  · subst j
    rw [ite_eq_left rfl,abs_one,attenuate_self,mul_one]
    exact le_add_of_nonneg_left t
  rw [ite_eq_right d,abs_zero]
  exact mul_nonneg (by positivity) (exp_pos _).le

include p geo hV

theorem cost_mul_vector (b : 0 ≤ B) (c : 0 ≤ C) (i : I) :
    (∑ j, 2^n * (B*attenuate G α i j) * (C*exp (α/2*G.d i j))) ≤
      productCost V α B C s n := by
  have t := geo.shell hV p i
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2^n*B*C))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have d : attenuate G α i j * exp (α/2*G.d i j) = exp (-(α/2)*G.d i j) := by
    rw [attenuate,← exp_add]
    congr 1
    ring
  rw [← d]
  exact le_of_eq (by ring)

theorem MatrixTest.mulVec (h : MatrixTest G α n B x H)
    (a : VectorTest G α n C x F) (b : 0 ≤ B) (c : 0 ≤ C) :
    VectorTest G (α/2) n (productCost V α B C s n) x (fun y => H y *ᵥ F y) := by
  intro i
  simp only [Matrix.mulVec,dotProduct]
  apply Test.total _ (cost_mul_vector p geo hV b c i)
  intro j
  have r := half_le_self p.le
  exact ((h i j).weaken r le_rfl le_rfl).product
    (((a j).weaken r le_rfl le_rfl).move (half_pos p).le i)

end KSVacuum.Hessian.Coordinates
