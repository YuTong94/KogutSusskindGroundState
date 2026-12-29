import KSVacuum.LocalJetMatrixDerivative

/-!
# Separating a derivative label and restoring an order of spatial decay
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

theorem MatrixTest.separate (a : MatrixTest G α (n+1) B x H) (b : 0 ≤ B)
    (e : β ≤ α/2) (q : 0 ≤ α) (k : I) :
    MarkedMatrix G β n (fun i => attenuate G β i k) B x (matrixGrad k H) := by
  intro i j
  apply ((a i j).separate k).weaken e le_rfl
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (attenuate_mono G e i k) b)
    (attenuate_mono G (e.trans (half_le_self q)) i j) (exp_pos _).le
    (mul_nonneg b (exp_pos _).le)

theorem MatrixTest.start (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x)
    (v : ∀ i j, |H x i j| ≤ B*attenuate G α i j) :
    MatrixTest G α 0 B x H := by
  intro i j
  refine ⟨a i j,(abs_nonneg _).trans (v i j),?_,?_⟩
  · rintro (_|r) hr u
    · rw [at_empty]
      exact v i j
    omega
  intro r e u k
  have := k.isLt
  omega

theorem MatrixTest.assemble (a : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x)
    (v : ∀ i j, |H x i j| ≤ B*attenuate G α i j) (e : 0 ≤ α)
    (d : ∀ k, MarkedMatrix G α n (fun i => attenuate G α i k) B x (matrixGrad k H)) :
    MatrixTest G α (n+1) B x H := by
  intro i j
  apply Test.assemble (a i j) (v i j) e
  intro k
  rw [mul_right_comm]
  exact d k i j

theorem MarkedMatrix.negative (a : MarkedMatrix G α n w B x H)
    (d : K =ᶠ[𝓝 x] fun y => -(H y)) (l : B ≤ C) (m : ∀ i, 0 ≤ w i) :
    MarkedMatrix G α n w C x K := by
  intro i j
  have t := (a i j).scale (-1)
  simp only [abs_neg,abs_one,one_mul,neg_one_mul] at t
  apply Test.congr (t.weaken le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (m i)) (exp_pos _).le))
  exact d.mono fun y h => congrArg (fun M : Mat I => M i j) h

end KSVacuum.Hessian.Coordinates
