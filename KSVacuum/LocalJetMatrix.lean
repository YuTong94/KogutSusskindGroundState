import KSVacuum.LocalJetScalar

/-!
# Mixed derivative tests for matrix entries with two retained positions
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

theorem Test.scale (h : Test x n w B f) (b : ℝ) :
    Test x n w (|b| * B) (fun y => b*f y) := by
  refine ⟨contDiffAt_const.mul h.smooth,mul_nonneg (abs_nonneg _) h.pos,?_,?_⟩
  · intro r e j
    rw [entry_scale h.smooth,abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound _ e j) (abs_nonneg _)
  intro r e j a
  rw [entry_scale h.smooth,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.leg _ e j a) (abs_nonneg _)

theorem Test.add (h : Test x n w B f) (t : Test x n w C g) :
    Test x n w (B+C) (fun y => f y + g y) := by
  have d (r) (j : Fin r → I) := entry_add j (h.smooth.of_le (by simp)) (t.smooth.of_le (by simp))
  refine ⟨h.smooth.add t.smooth,add_nonneg h.pos t.pos,?_,?_⟩
  · intro r e j
    change |entry (f+g) x j| ≤ _
    rw [d]
    exact combine (h.bound _ e j) (t.bound _ e j)
  intro r e j a
  change |entry (f+g) x j| ≤ _
  rw [d,add_mul]
  exact combine (h.leg _ e j a) (t.leg _ e j a)

theorem Test.constant (e : |A| ≤ B) (h : ∀ i, 0 ≤ w i) :
    Test x n w B (fun _ => A) := by
  have b := (abs_nonneg _).trans e
  refine ⟨contDiffAt_const,b,?_,?_⟩
  · rintro (_|r) _ j
    · rwa [at_empty]
    simpa [entry,iteratedFDeriv_succ_const] using b
  rintro (_|r) _ j a
  · exact Fin.elim0 a
  simpa [entry,iteratedFDeriv_succ_const] using mul_nonneg b (h (j a))

def MarkedMatrix (G : Grid I) (α : ℝ) (n : ℕ) (w : I → ℝ) (B : ℝ) (x : I → ℝ)
    (H : (I → ℝ) → Mat I) :=
  ∀ i j, Test x n (attenuate G α i) (B*w i*attenuate G α i j) (fun y => H y i j)

def MatrixTest (G : Grid I) (α : ℝ) (n : ℕ) (B : ℝ) (x : I → ℝ)
    (H : (I → ℝ) → Mat I) :=
  ∀ i j, Test x n (attenuate G α i) (B*attenuate G α i j) (fun y => H y i j)

theorem MatrixTest.unmarked (h : MatrixTest G α n B x H) :
    MarkedMatrix G α n (fun _ => 1) B x H := by simpa only [MarkedMatrix,MatrixTest,mul_one] using h

theorem MatrixTest.weaken (h : MatrixTest G α n B x H) (a : 0 ≤ B)
    (e : β ≤ α) (l : r ≤ n) (b : B ≤ C) : MatrixTest G β r C x H :=
  fun i j => (h i j).weaken e l
    (mul_le_mul b (attenuate_mono G e _ _) (exp_pos _).le (a.trans b))

end KSVacuum.Hessian.Coordinates
