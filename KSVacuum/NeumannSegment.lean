import KSVacuum.NeumannDiagonal
import KSVacuum.NeumannTilt

/-!
# Weighted strong monotonicity of the gradient on a rectangular box
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Cube.Matrix
variable {B : Box I} {P : Potential I} {w x m : I → ℝ} {b : ℝ}

/-- The derivative of component i in direction j. This convention lets
us avoid invoking symmetry of mixed partials. -/
def Potential.jac (P : Potential I) (x : I → ℝ) (i j : I) := P.H j i x

omit [DecidableEq I] in
theorem swap_lower {H : I → I → ℝ} (h : Lower H b) : Lower (fun i j => H j i) b := by
  intro y
  apply (h y).trans_eq
  simp only [act, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Potential.along (P : Potential I) (x y : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (fun u : ℝ => P.A i (x + u • y)) (act (P.jac (x+t • y)) y i) t :=
  directional (fun j => P.dA j i) x y t

theorem force (hm : m ∈ B.carrier) (hx : x ∈ B.carrier)
    (h : ∀ z ∈ B.carrier, Lower (conjugate (P.jac z) w) b) :
    b * (∑ i, exp (w i)^2 * (x i - m i)^2) ≤
      ∑ i, exp (w i)^2 * (x i - m i) * (P.A i x - P.A i m) := by
  let y := x - m
  let a := fun i => exp (w i)^2 * y i
  let f := fun t : ℝ => ∑ i, a i * P.A i (m+t • y)
  let g := fun t : ℝ => ∑ i, a i * act (P.jac (m+t • y)) y i
  have d (t : ℝ) : HasDerivAt f (g t) t :=
    HasDerivAt.fun_sum fun i _ => (P.along m y i t).const_mul (a i)
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  have ht' : m + t • y ∈ B.carrier :=
    (convex_Icc B.lo B.hi).add_smul_sub_mem hm hx (Ioo_subset_Icc_self ht)
  have p := h _ ht' (fun i => exp (w i)*y i)
  simp_rw [act_conjugate, mul_pow] at p
  apply p.trans
  have k : m + y = x := add_sub_cancel _ _
  refine le_trans (b := g t) (le_of_eq (sum_congr rfl fun i _ => ?_)) ?_
  · unfold a
    ring
  rw [e]
  simp only [f, one_smul, zero_smul, k, add_zero, sub_zero, div_one, ← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [mul_sub]; rfl)

end KSVacuum.Neumann
