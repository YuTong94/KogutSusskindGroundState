import KSVacuum.CubeQuadratic
import KSVacuum.ProductMargin

/-!
# Quadratic integration on a measurable subset of the fixed cube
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

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem subset_change (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (m : MeasurableSet S) (t : S ⊆ closedBall 0 R) (Y : (I → ℝ) → ℝ) (z : ℝ) :
    ∫ x in S, exp (-E x/z) * Y x =
      exp (-E 0/z) * ∫ w in chart Q '' S,
        exp (-(∑ i, (w i)^2)/(2*z)) * jacobian (chart Q) (closedBall 0 R) w *
          Y (back (chart Q) (closedBall 0 R) w) := by
  have q := (h.inverse s).1
  have p := h.chart_lipschitz.continuousOn
  have d := (isCompact_closedBall _ _).image_of_continuousOn p
  have l := m.image_of_continuousOn_injOn (p.mono t) (q.mono t)
  have f := h.change_of_variables s e (S.indicator Y) z
  have a (x : I → ℝ) : exp (-E x/z) * S.indicator Y x =
      S.indicator (fun y => exp (-E y/z)*Y y) x := by
    by_cases j : x ∈ S <;> simp [j]
  simp_rw [a] at f
  rw [setIntegral_indicator m,Set.inter_eq_self_of_subset_right t] at f
  rw [f]
  apply congrArg (exp (-E 0/z) * ·)
  conv_rhs => rw [← Set.inter_eq_self_of_subset_right (Set.image_mono (f:=chart Q) t),
    ← setIntegral_indicator l]
  apply setIntegral_congr_fun d.measurableSet
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  by_cases j : x ∈ S
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ j),back_eq q hx,Set.indicator_of_mem j]
  · rw [Set.indicator_of_notMem (mt (q.mem_image_iff t hx).mp j),back_eq q hx,
      Set.indicator_of_notMem j,mul_zero]

end Family

end KSVacuum.Hessian
