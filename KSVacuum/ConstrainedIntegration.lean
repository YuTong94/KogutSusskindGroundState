import KSVacuum.RegularEstimate

/-!
# From local convexity comparisons to the normalized regular integral
-/

noncomputable section
open Finset Real MeasureTheory Metric
namespace KSVacuum.Hessian
open Cube.Matrix Matrix Perturbed
open scoped MatrixOrder NNReal

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}
variable {G : Grid I} {R z : ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {A W : (I → ℝ) → ℝ} {S : Set (I → ℝ)}
variable [DecidableEq I] {u : I → ℝ}

theorem Comparison.regular_integral (v : Comparison G α c M V k R L Q J) (hr : 0 < R)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (r : R ≤ cubeSize V α (c/2) M L k)
    (j : ‖F 0‖ ≤ force V α (c/2) M R k) :
    ∃ u, F u = 0 ∧ ‖u‖ ≤ R/2 ∧
      (∀ y ∈ closedBall 0 R, F y = 0 → y = u) ∧
      ∀ (A W : (I → ℝ) → ℝ) (B a b : ℝ),
        let H := radial (fun x => Q (u+x))
        Extends H (R/2) (fun x => A (u+x)) W →
        Perturbed.Variation (chart H '' closedBall 0 (R/2)) B W →
        0 < a → 2*rootCost V α (c/2) (2*M) k*a ≤ b →
        ∃ Y, Potential B Y ∧ (∃ D, ∀ x, |Y x| ≤ D) ∧
          Extends H (R/2) (fun x => A (u+x)) Y ∧
          ExpansionOn (fun x => E (u+x)) (fun x => A (u+x)) Y (R/2) B a b := by
  obtain ⟨p,s⟩ := contractions hr.le r
  have e := force_bound j
  obtain ⟨u,o,q,m,w,_⟩ := v.family.quadratic d g p e s
  have n := q.trans e
  refine ⟨u,o,n,m,?_⟩
  intro A W B a b H f l ha t
  apply (v.family.recenter n).average.all_regions s _ f l ha t
  intro x hx
  rw [add_zero]
  exact w x hx

end KSVacuum.Hessian
