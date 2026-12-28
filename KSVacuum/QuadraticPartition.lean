import KSVacuum.QuadraticDensity

/-!
# Finite positive partition functions and their logarithms on the image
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
variable {A : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem positive_mass (hu : ‖u‖ ≤ R/2) (hr : 0 < R)
    (e : ContinuousOn E (closedBall 0 R)) (p : ContinuousOn A (closedBall 0 R)) (r : ℝ) :
    0 < ∫ x in closedBall 0 (R/2), exp (-E (u+x)/r - A (u+x)) := by
  let s := closedBall (0 : I → ℝ) (R/2)
  let f (x : I → ℝ) := exp (-E (u+x)/r - A (u+x))
  have d : Set.MapsTo (fun x => u+x) s (closedBall 0 R) := fun _ hx => in_cube hu hx
  have v : ContinuousOn (fun x => u+x) s := by fun_prop
  have q : ContinuousOn f s := Real.continuous_exp.comp_continuousOn
    (((e.comp v d).neg.div_const r).sub (p.comp v d))
  have a : IntegrableOn f s MeasureTheory.volume :=
    q.integrableOn_compact (isCompact_closedBall _ _)
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) a).mpr
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall (fun _ => (exp_pos _).ne'),
    Measure.restrict_apply_univ]
  exact measure_closedBall_pos _ _ (half_pos hr)

def relativeDensity (Q : (I → ℝ) → Mat I) (u : I → ℝ) (R : ℝ)
    (A : (I → ℝ) → ℝ) (r : ℝ) (w : I → ℝ) :=
  exp (-(∑ i, (w i)^2)/(2*r) -
    transformed (fun x => A (u+x)) (coordinates Q u) (R/2) w)

theorem Family.partition (h : Family G α c M V k R L Q) (hr : 0 < R)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (b : sensitivity α c M V k * (L*R) ≤ 1/2)
    (j : 2*sensitivity α c M V k * ‖F 0‖ ≤ R/2)
    (s : Small V α c (2*M) k (2*L) (R/2)) :
    ∃ u, F u = 0 ∧ ‖u‖ ≤ R/2 ∧
      ∀ (A : (I → ℝ) → ℝ), ContinuousOn A (closedBall 0 R) → ∀ r : ℝ, 0 < r →
        let D := coordinates Q u '' closedBall 0 (R/2)
        let ρ := relativeDensity Q u R A r
        IntegrableOn ρ D ∧ 0 < (∫ w in D, ρ w) ∧
          -log (∫ x in closedBall 0 (R/2), exp (-E (u+x)/r - A (u+x))) =
            E u/r - log (∫ w in D, ρ w) := by
  obtain ⟨u,o,v,q⟩ := h.integrate d g b j s
  refine ⟨u,o,v,fun A p r _ => ?_⟩
  intro D ρ
  have z := positive_mass v hr (fun x hx => (d x hx).continuousAt.continuousWithinAt) p r
  have e : (∫ x in closedBall 0 (R/2), exp (-E (u+x)/r - A (u+x))) =
      exp (-E u/r) * ∫ w in D, ρ w := q A r
  rw [e] at z ⊢
  have w := pos_of_mul_pos_right z (exp_pos _).le
  refine ⟨?_,w,?_⟩
  · by_contra l
    exact w.ne' (integral_undef l)
  rw [log_mul (exp_pos _).ne' w.ne',log_exp]
  ring

end KSVacuum.Hessian
