import KSVacuum.VarianceRootMarked
import KSVacuum.LocalJetVariationBound

/-!
# Transferring exterior changes between free-coordinate locations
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


def depthWeight (G : Hessian.Grid I) (α : ℝ) (a : I) (S : ℕ) (i : I) :=
  exp (-α * ((S-G.dist a i : ℕ):ℝ))

theorem depth_pos : 0 < depthWeight G α a S i := exp_pos _

theorem depth_local (h : G.dist a i = 0) : depthWeight G α a S i = exp (-α*S) := by
  rw [depthWeight,h,Nat.sub_zero]

include l in
theorem depth_mono (a : I) (S : ℕ) (i : I) :
    depthWeight G β a S i ≤ depthWeight G α a S i :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg l) (Nat.cast_nonneg _))

include p in
theorem depth_move (a : I) (S : ℕ) (i j : I) :
    depthWeight G α a S j ≤ depthWeight G α a S i * exp (α*G.d i j) := by
  rw [depthWeight,depthWeight,← exp_add,exp_le_exp]
  have h : (((S-G.dist a i : ℕ):ℝ)) ≤ ((S-G.dist a j : ℕ):ℝ) + G.d i j := by
    unfold Hessian.Grid.d
    exact_mod_cast show S-G.dist a i ≤ S-G.dist a j + G.dist i j by
      have := G.triangle a i j
      omega
  linarith only [mul_le_mul_of_nonneg_left h p.le]

theorem depth_split {u : ℝ} (b : 0 ≤ B) (c : 0 ≤ C)
    (h : |u| ≤ B * depthWeight G α a S i) (e : |u| ≤ C * attenuate G β i j) :
    |u| ≤ (B+C) * depthWeight G (α/2) a S i * attenuate G (β/2) i j := by
  have hp : 0 < depthWeight G (α/2) a S i := depth_pos
  have hq : 0 < attenuate G (β/2) i j := exp_pos _
  rcases le_total (depthWeight G (α/2) a S i) (attenuate G (β/2) i j) with d|d
  · have s : depthWeight G α a S i = depthWeight G (α/2) a S i * depthWeight G (α/2) a S i := by
      rw [depthWeight,depthWeight,← exp_add]
      congr 1
      ring
    rw [s,← mul_assoc] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right c) hp.le)
      d hp.le (by positivity))
  have s : attenuate G β i j = attenuate G (β/2) i j * attenuate G (β/2) i j := by
    rw [attenuate,attenuate,← exp_add]
    congr 1
    ring
  rw [s,← mul_assoc] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_left b) d hq.le (by positivity)) hq.le)

variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)

include geo v p q in
theorem depth_variation {s : Set (I → ℝ)} (s₀ : Convex ℝ s)
    (t : ∀ u ∈ s, Test u n (attenuate G β i) B f)
    (hn : 1 ≤ n) (l : α ≤ β/2) (c : 0 ≤ C) (hx : x ∈ s) (hy : y ∈ s)
    (h : ∀ j, |x j - y j| ≤ C * depthWeight G α a S j) :
    |f x - f y| ≤ B * price V β d * C * depthWeight G α a S i := by
  rw [mul_assoc (B * price V β d)]
  apply Test.variation_on s₀ t hn geo v q l (mul_nonneg c depth_pos.le) hx hy
  intro j
  rw [mul_assoc]
  exact (h j).trans (mul_le_mul_of_nonneg_left (depth_move p a S i j) c)

end KSVacuum.Perturbed.Variance.Roots
