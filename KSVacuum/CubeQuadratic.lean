import KSVacuum.CubeMinimum

/-!
# A local-to-global criterion for a single constrained integration

The thresholds involve the reference gap, the row and column bounds,
the shell growth constants and a Lipschitz constant for the Hessian.
They do not involve the total number of coordinates.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}
variable [DecidableEq I] {u : I → ℝ}
open MeasureTheory
open scoped MatrixOrder NNReal

theorem Comparison.integrate (v : Comparison G α c M V k R L Q J) (hr : 0 < R)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (b : R ≤ cubeSize V α (c/2) M L k)
    (j : ‖F 0‖ ≤ force V α (c/2) M R k) :
    ∃ u, F u = 0 ∧ ‖u‖ ≤ 2*sensitivity α (c/2) M V k * ‖F 0‖ ∧ ‖u‖ ≤ R/2 ∧
      (∀ y ∈ closedBall 0 R, F y = 0 → y = u) ∧
      (∀ x ∈ closedBall 0 R, E u + c/4 * ∑ i, (x i-u i)^2 ≤ E x) ∧
      (∀ x ∈ closedBall 0 (R/2), E (u+x) = E u + (∑ i, (coordinates Q u x i)^2)/2) ∧
      Set.InjOn (coordinates Q u) (closedBall 0 (R/2)) ∧
      (∀ z : I → ℝ, 2*rootCost V α (c/2) (2*M) k*‖z‖ ≤ R/2 →
        ∃! x, x ∈ closedBall 0 (R/2) ∧ coordinates Q u x = z) ∧
      ∀ (A : (I → ℝ) → ℝ), ContinuousOn A (closedBall 0 R) → ∀ r : ℝ, 0 < r →
        let D := coordinates Q u '' closedBall 0 (R/2)
        let ρ := relativeDensity Q u R A r
        IntegrableOn ρ D ∧ 0 < (∫ w in D, ρ w) ∧
          -log (∫ x in closedBall 0 (R/2), exp (-E (u+x)/r - A (u+x))) =
            E u/r - log (∫ w in D, ρ w) := by
  obtain ⟨a,s⟩ := contractions hr.le b
  have e := force_bound j
  obtain ⟨u,o,p,m,q,i,w,_⟩ := v.family.quadratic d g a e s
  obtain ⟨y,l,t,z⟩ := v.family.partition hr d g a e s
  have mem (x : I → ℝ) (h : ‖x‖ ≤ R/2) : x ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    exact h.trans (half_le_self hr.le)
  have eq := m y (mem y t) l
  subst y
  refine ⟨u,o,p,p.trans e,m,?_,q,i,w,z⟩
  intro x hx
  rw [show c/4 = c/2/2 by ring]
  exact v.family.minimum d g (mem _ (p.trans e)) o hx

end KSVacuum.Hessian
