import KSVacuum.CoverKernelMatchedAxis

/-!
# Derivative transfer by interpolation along one locally matching pair of coordinate axes
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}


variable (u : ∀ z, Test z 2 (fun _ => 1) B f) (v : ∀ z, Test z 2 (fun _ => 1) B g)
include u v

theorem probe_curvature (x : I → ℝ) (i : I) (y : J → ℝ) (j : J) (t : ℝ) :
    ‖iteratedFDeriv ℝ 2 (f ∘ probe x i - g ∘ probe y j) t‖ ≤ 2*B := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_one]
  have e : deriv (f ∘ probe x i - g ∘ probe y j) =
      grad i f ∘ probe x i - grad j g ∘ probe y j :=
    funext fun s => ((probe_derivative u x i s).sub (probe_derivative v y j s)).deriv
  have c := probe_derivative (fun z => (u z).derivative i) x i t
  have d := probe_derivative (fun z => (v z).derivative j) y j t
  rw [e,(c.sub d).deriv,Real.norm_eq_abs,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (((u _).derivative i).derivative i).value (((v _).derivative j).derivative j).value)

def slopeCost (B C R : ℝ) := nextCost C (2*B) (R/2)

theorem probe_compare (r : 0 < R) (s : 0 ≤ S) (a : 0 ≤ α) (c : 0 ≤ C)
    (e : ∀ t : ℝ, ‖t‖ ≤ R/2 →
      |f (probe x i t) - g (probe y j t)| ≤ C * exp (-α*S)) :
    |grad i f x - grad j g y| ≤ slopeCost B C R * exp (-(α/2)*S) := by
  have p := derivative_step (f := f ∘ probe x i - g ∘ probe y j)
    (half_pos r) (mul_nonneg a s) c (mul_nonneg zero_le_two (u x).pos)
    (fun t _ => (probe_smooth u x i t).sub (probe_smooth v y j t))
    (fun t ht => by rw [Real.norm_eq_abs,← neg_mul]; exact e t ht)
    (fun t _ => probe_curvature u v x i y j t)
    (show ‖(0:ℝ)‖ ≤ R/2/2 by rw [norm_zero]; positivity)
  rw [← norm_deriv_eq_norm_fderiv,((probe_derivative u x i 0).sub
    (probe_derivative v y j 0)).deriv,Real.norm_eq_abs,show -(α*S/2) = -(α/2)*S by ring] at p
  simpa only [probe,zero_smul,add_zero,slopeCost] using p

end Compare

end KSVacuum.Hessian.Cover
