import KSVacuum.VarianceSymmetryGerm
import KSVacuum.VarianceEndpoints

/-!
# Invariance of all four logarithmic coefficients from local covariance of the input functions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
variable {x : I → ℝ} {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U W : Fields I} {m : ℕ}

def pullFields (T : (I → ℝ) →L[ℝ] (I → ℝ)) (U : Fields I) : Fields I :=
  fun r => U r ∘ T

namespace Orthogonal
variable (h : Orthogonal T) (d : Data p U)
include h d

theorem coeff_pull (s r : ℕ) :
    coeff (pullFields T U) s r = coeff U s r ∘ T := by
  funext x
  exact (h.coeff_germ d (x := x) (W := pullFields T U) (m := r)
    (fun _ _ => EventuallyEq.rfl) s r le_rfl).eq_of_nhds

theorem order_germ (e : ∀ i ≤ m, W i =ᶠ[𝓝 x] U i ∘ T) (t : ℝ) (n : ℕ) (v : n ≤ m) :
    order W t n =ᶠ[𝓝 x] order U t n ∘ T := by
  have a (s) : layer W n s =ᶠ[𝓝 x] layer U n s ∘ T := by
    unfold layer
    split
    · exact h.coeff_germ d e s (n-s) (by omega)
    exact EventuallyEq.rfl
  filter_upwards [a 0,a 1,a 2,a 3] with y h₀ h₁ h₂ h₃
  simp only [order,cubic,Function.comp_apply,h₀,h₁,h₂,h₃]

theorem polynomial_germ (e : ∀ i ≤ 3, W i =ᶠ[𝓝 0] U i ∘ T) (z : ℝ) :
    polynomial W z = polynomial U z := by
  rw [polynomial_eq,polynomial_eq]
  refine sum_congr rfl fun n hn => congrArg (fun t => z^n*t) ?_
  rw [mem_range] at hn
  refine sum_congr rfl fun s _ => ?_
  have a := (h.coeff_germ d e s (n-s) (by omega)).eq_of_nhds
  simpa only [Function.comp_apply,map_zero] using a

theorem polynomial_pull (z : ℝ) : polynomial (pullFields T U) z = polynomial U z :=
  h.polynomial_germ d (fun _ _ => EventuallyEq.rfl) z

end Orthogonal

end KSVacuum.Perturbed.Variance
