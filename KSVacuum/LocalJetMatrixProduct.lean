import KSVacuum.LocalJetMatrixSum

/-!
# Products of localized matrices with a prescribed retained row weight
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

include p geo hV

theorem MarkedMatrix.product (a : MarkedMatrix G α n u B x H)
    (d : MarkedMatrix G α n v C x K) (b : 0 ≤ B) (c : 0 ≤ C)
    (m : 0 ≤ β) (e : β ≤ α/8)
    (l : ∀ i j, u i * v j ≤ w i * exp (β*G.d i j)) (q : ∀ i, 0 ≤ w i) :
    MarkedMatrix G β n w (productCost V α B C s n) x (fun y => H y * K y) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply Test.total _ (retained_sum p geo hV m e b c i j (l i) (q i))
  intro k
  have z : β ≤ α := by linarith
  exact ((a i k).weaken z le_rfl le_rfl).product (((d k j).weaken z le_rfl le_rfl).move m i)

theorem MatrixTest.product (a : MatrixTest G α n B x H)
    (d : MatrixTest G α n C x K) (b : 0 ≤ B) (c : 0 ≤ C) :
    MatrixTest G (α/8) n (productCost V α B C s n) x (fun y => H y * K y) := by
  have m : 0 ≤ α/8 := by positivity
  have l (i j : I) : 1 * 1 ≤ 1 * exp (α/8*G.d i j) :=
    mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (mul_nonneg m (G.nonneg ..))) zero_le_one
  simpa only [MarkedMatrix,MatrixTest,mul_one] using a.unmarked.product p geo hV d.unmarked b c
    m le_rfl (w := fun _ => 1) l (fun _ => zero_le_one)

omit p geo hV in
omit [Fintype I] in
theorem retain_right (m : 0 ≤ β) (e : β ≤ α) (i j k : I) :
    1 * attenuate G α j k ≤ attenuate G β i k * exp (β*G.d i j) := by
  simp only [one_mul,attenuate,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (G.tri i j k) m,
    mul_le_mul_of_nonneg_right e (G.nonneg j k)]

theorem MatrixTest.retain (a : MatrixTest G α n B x H) (k : I)
    (d : MarkedMatrix G α n (fun j => attenuate G α j k) C x K)
    (b : 0 ≤ B) (c : 0 ≤ C) :
    MarkedMatrix G (α/8) n (fun i => attenuate G (α/8) i k) (productCost V α B C s n)
      x (fun y => H y * K y) := by
  have m : 0 ≤ α/8 := by positivity
  exact a.unmarked.product p geo hV d b c m le_rfl
    (fun i j => retain_right m (by linarith) i j k) (fun _ => (exp_pos _).le)

theorem MarkedMatrix.retain (k : I)
    (a : MarkedMatrix G α n (fun j => attenuate G α j k) B x H)
    (d : MatrixTest G α n C x K) (b : 0 ≤ B) (c : 0 ≤ C) :
    MarkedMatrix G (α/8) n (fun i => attenuate G (α/8) i k) (productCost V α B C s n)
      x (fun y => H y * K y) := by
  have m : 0 ≤ α/8 := by positivity
  apply a.product p geo hV d.unmarked b c m le_rfl _ (fun _ => (exp_pos _).le)
  intro i j
  exact mul_le_mul (attenuate_mono G (by linarith) _ _)
    (one_le_exp_iff.mpr (mul_nonneg m (G.nonneg ..))) zero_le_one (exp_pos _).le

end KSVacuum.Hessian.Coordinates
