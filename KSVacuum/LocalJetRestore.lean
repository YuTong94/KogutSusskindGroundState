import KSVacuum.LocalJetBuild

/-!
# Promoting a family of gradients to bounds for all pairs of derivative directions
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

theorem Spatial.assemble (a : ContDiffAt ℝ ∞ f x) (b : 0 ≤ B)
    (h : ∀ i, Test x n (attenuate G α i) B (grad i f)) :
    Spatial G (α/2) (n+1) B x f := by
  refine ⟨a,b,?_⟩
  rintro (_|r) l u k m
  · exact Fin.elim0 k
  let i := u (Fin.last r)
  rw [at_last a]
  have y (d : Fin (r+1)) :
      |entry (grad i f) x (Fin.init u)| ≤ B*attenuate G α i (u d) := by
    refine Fin.lastCases ?_ (fun j => ?_) d
    · change _ ≤ B * attenuate G α i i
      rw [attenuate_self,mul_one]
      exact (h i).bound r (by omega) _
    exact (h i).leg r (by omega) (Fin.init u) j
  rcases le_total (G.d i (u k)) (G.d i (u m)) with e|e
  · by_cases z : 0 ≤ α
    · apply (y m).trans
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) b
      have q := G.tri (u k) i (u m)
      rw [G.flip (u k) i] at q
      nlinarith
    exact ((h i).bound r (by omega) _).trans (le_mul_of_one_le_right b
      (one_le_exp_iff.mpr (mul_nonneg (by linarith) (G.nonneg ..))))
  by_cases z : 0 ≤ α
  · apply (y k).trans
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) b
    have q := G.tri (u k) i (u m)
    rw [G.flip (u k) i] at q
    nlinarith
  exact ((h i).bound r (by omega) _).trans (le_mul_of_one_le_right b
    (one_le_exp_iff.mpr (mul_nonneg (by linarith) (G.nonneg ..))))

def VectorTest (G : Grid I) (α : ℝ) (n : ℕ) (C : ℝ)
    (x : I → ℝ) (F : (I → ℝ) → I → ℝ) :=
  ∀ i, Test x n (attenuate G α i) C (fun y => F y i)

theorem VectorTest.smooth (h : VectorTest G α n C x F) :
    ContDiffAt ℝ ∞ F x := contDiffAt_pi.mpr fun i => (h i).smooth

theorem VectorTest.weaken (h : VectorTest G α n C x F) (e : β ≤ α)
    (l : r ≤ n) : VectorTest G β r C x F :=
  fun i => (h i).weaken e l le_rfl

end KSVacuum.Hessian.Coordinates
