import KSVacuum.QuadraticLogJacobian

/-!
# The logarithmic correction in quadratic coordinates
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

def transformed (A : (I → ℝ) → ℝ) (f : (I → ℝ) → (I → ℝ)) (R : ℝ) (w : I → ℝ) :=
  A (back f (closedBall 0 R) w) - log (jacobian f (closedBall 0 R) w)

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem positive_jacobian (s : Small V α c M k L R) :
    ∀ᵐ w ∂MeasureTheory.volume.restrict (chart Q '' closedBall 0 R),
      0 < jacobian (chart Q) (closedBall 0 R) w := by
  rw [ae_restrict_iff' ((isCompact_closedBall _ _).image_of_continuousOn
    h.chart_lipschitz.continuousOn).measurableSet]
  have a := h.inverse s
  exact jacobian_pos h.chart_lipschitz a.1 (back_lip
    (K:=⟨2*rootCost V α c M k,mul_nonneg (by norm_num) (h.center.rootCost_nonneg h.volume k)⟩)
    a.1 a.2.2)

theorem density (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (A : (I → ℝ) → ℝ) (r : ℝ) :
    ∫ x in closedBall 0 R, exp (-E x/r - A x) =
      exp (-E 0/r) * ∫ w in chart Q '' closedBall 0 R,
        exp (-(∑ i, (w i)^2)/(2*r) - transformed A (chart Q) R w) := by
  conv_lhs => simp only [sub_eq_add_neg,exp_add]
  rw [h.change_of_variables s e (fun x => exp (-A x)) r]
  apply congrArg (exp (-E 0/r) * ·)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [h.positive_jacobian s] with w hw
  rw [transformed,sub_sub_eq_add_sub,sub_eq_add_neg,exp_add,exp_add,exp_log hw]

theorem integrate (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (b : sensitivity α c M V k * (L*R) ≤ 1/2)
    (j : 2*sensitivity α c M V k * ‖F 0‖ ≤ R/2)
    (s : Small V α c (2*M) k (2*L) (R/2)) :
    ∃ u, F u = 0 ∧ ‖u‖ ≤ R/2 ∧
      ∀ (A : (I → ℝ) → ℝ) (r : ℝ),
        ∫ x in closedBall 0 (R/2), exp (-E (u+x)/r - A (u+x)) =
          exp (-E u/r) * ∫ w in coordinates Q u '' closedBall 0 (R/2),
            exp (-(∑ i, (w i)^2)/(2*r) -
              transformed (fun x => A (u+x)) (coordinates Q u) (R/2) w) := by
  obtain ⟨u,o,p,_,e,_⟩ := h.quadratic d g b j s
  have a := (h.recenter (p.trans j)).average
  refine ⟨u,o,p.trans j,fun A r => ?_⟩
  have q := a.density (E:=fun x => E (u+x)) s
    (fun x hx => by rw [add_zero]; exact e _ hx) (fun x => A (u+x)) r
  rw [add_zero] at q
  exact q

end Family
end KSVacuum.Hessian
