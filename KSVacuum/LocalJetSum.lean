import KSVacuum.LocalJetSpatial

/-!
# Summing over a contracted index while retaining decay on the other legs
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {F : I → (I → ℝ) → ℝ} (geo : G.Growth V s) (hV : 0 ≤ V)
  (p : 0 < α) (b : 0 ≤ B) (a : ∀ i, Test x n (attenuate G α i) B (F i))

omit [Fintype I] in
include p b in
theorem split_legs {y : ℝ} (i u v : I) (h : y ≤ B*attenuate G α i u)
    (g : y ≤ B*attenuate G α i v) :
    y ≤ B * attenuate G (α/4) u v * exp (-(α/2)*G.d u i) := by
  rw [mul_assoc,attenuate,← exp_add]
  have j := G.tri u i v
  rw [G.flip u i] at j ⊢
  rcases le_total (G.d i v) (G.d i u) with l|l
  · apply h.trans
    apply mul_le_mul_of_nonneg_left _ b
    rw [attenuate,exp_le_exp]
    nlinarith
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ b
  rw [attenuate,exp_le_exp]
  nlinarith

include b a

omit b in
theorem Test.sum_value : |∑ i, F i x| ≤ Fintype.card I * B :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (a i).value).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

include geo hV p

theorem Test.collect : Spatial G (α/4) n (B*price V α s) x (fun y => ∑ i, F i y) := by
  refine ⟨ContDiffAt.sum (fun i _ => (a i).smooth),mul_nonneg b (price_nonneg hV p s),?_⟩
  intro r e j u v
  rw [entry_total j (fun i => (a i).smooth.of_le (by simp)),mul_right_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (geo.shell hV p (j u))
    (mul_nonneg b (exp_pos _).le))
  rw [mul_sum]
  exact sum_le_sum fun i _ => split_legs p b i (j u) (j v)
    ((a i).leg r e j u) ((a i).leg r e j v)

end KSVacuum.Hessian.Coordinates
