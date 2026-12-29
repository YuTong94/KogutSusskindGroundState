import KSVacuum.VarianceSymmetryContractions
import KSVacuum.VarianceOrders

/-!
# Germs of the recursive coefficients under an orthogonal change
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
variable {x : I → ℝ} {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U W : Fields I} {m : ℕ}

omit [Fintype I] in
theorem germ_grad (e : f =ᶠ[𝓝 x] g) (i : I) : grad i f =ᶠ[𝓝 x] grad i g := by
  filter_upwards [e.fderiv (𝕜 := ℝ)] with y hy
  rw [grad,grad,hy]

omit [Fintype I] in
theorem germ_total {A : Type} (s : Finset A) {a b : A → (I → ℝ) → ℝ}
    (h : ∀ i ∈ s, a i =ᶠ[𝓝 x] b i) :
    (fun y => ∑ i ∈ s, a i y) =ᶠ[𝓝 x] (fun y => ∑ i ∈ s, b i y) := by
  filter_upwards [(eventually_all_finset s).mpr h] with y hy
  exact sum_congr rfl hy

theorem germ_lap (e : f =ᶠ[𝓝 x] g) : lap f =ᶠ[𝓝 x] lap g :=
  germ_total univ (a := fun i => grad i (grad i f)) (b := fun i => grad i (grad i g))
    fun i _ => germ_grad (germ_grad e i) i

theorem germ_join {u v : (I → ℝ) → ℝ}
    (e : f =ᶠ[𝓝 x] g) (d : u =ᶠ[𝓝 x] v) : join f u =ᶠ[𝓝 x] join g v :=
  germ_total univ (a := fun i y => grad i f y * grad i u y)
    (b := fun i y => grad i g y * grad i v y) fun i _ => (germ_grad e i).mul (germ_grad d i)

namespace Orthogonal
variable (h : Orthogonal T) (d : Data p U)
  (e : ∀ r ≤ m, W r =ᶠ[𝓝 x] U r ∘ T)
include h d e

theorem coeff_germ (s r : ℕ) (hr : r ≤ m) :
    coeff W s r =ᶠ[𝓝 x] coeff U s r ∘ T := by
  induction s using Nat.strong_induction_on generalizing r with
  | ind s ih =>
    cases s with
    | zero =>
      rw [initial,initial]
      exact e r hr
    | succ s =>
      have t := germ_lap (ih s (by omega) r hr)
      rw [h.pull_lap (d.regular s r).smooth] at t
      have a : (fun y => ∑ b ∈ range (s+1), ∑ i ∈ range (r+1),
          join (coeff W b i) (coeff W (s-b) (r-i)) y) =ᶠ[𝓝 x]
          (fun y => ∑ b ∈ range (s+1), ∑ i ∈ range (r+1),
          join (coeff U b i) (coeff U (s-b) (r-i)) (T y)) := by
        apply germ_total
        intro b hb
        rw [mem_range] at hb
        apply germ_total
        intro i hi
        rw [mem_range] at hi
        have v := germ_join (ih b hb i (by omega)) (ih (s-b) (by omega) (r-i) (by omega))
        rw [h.pull_join (d.regular b i).smooth (d.regular (s-b) (r-i)).smooth] at v
        exact v
      filter_upwards [t,a] with y hy hz
      change lap (coeff W s r) y = lap (coeff U s r) (T y) at hy
      change coeff W (s+1) r y = coeff U (s+1) r (T y)
      apply mul_left_cancel₀ (by positivity : (2*((s:ℝ)+1)) ≠ 0)
      rw [recursion,recursion,hy,hz]

end Orthogonal

end KSVacuum.Perturbed.Variance
