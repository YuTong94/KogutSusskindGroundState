import KSVacuum.EdgeStencil

/-!
# A size-independent inverse bound for either cyclic stencil

The diagonal is treated separately from both off-diagonals. This
covers the longitudinal case, whose row sum can depend on the knot.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace Stencil
variable (p : Stencil) [NeZero m]

def op (m : ℕ) : (ZMod m → ℝ) →ₗ[ℝ] (ZMod m → ℝ) where
  toFun u i := p.diag i.val * u i + p.plus i.val * u (i+1) + p.minus i.val * u (i-1)
  map_add' u v := by ext; simp only [Pi.add_apply]; ring
  map_smul' a u := by ext; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem cross {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) (1/5)) (x y : ℝ) :
    -(x^2+y^2) ≤ 10*x*(a*y) := by
  nlinarith only [mul_nonneg h.1 (sq_nonneg (x+y)),
    mul_le_mul_of_nonneg_right h.2 (add_nonneg (sq_nonneg x) (sq_nonneg y))]

omit [NeZero m] in
theorem row_bound (u : ZMod m → ℝ) (i : ZMod m) :
    4*u i^2 - u (i+1)^2 - u (i-1)^2 ≤ u i^2 + 25*(p.op m u i)^2 := by
  have z : 4*u i^2 - u (i+1)^2 - u (i-1)^2 ≤ 10*u i*(p.op m u i) := by
    change _ ≤ 10*u i*(p.diag i.val * u i + p.plus i.val * u (i+1) + p.minus i.val * u (i-1))
    linarith only [cross (p.upper i.val) (u i) (u (i+1)),cross (p.lower i.val) (u i) (u (i-1)),
      mul_le_mul_of_nonneg_right (p.floor i.val) (sq_nonneg (u i))]
  linarith only [z,sq_nonneg (u i - 5*p.op m u i)]

theorem bound (u : ZMod m → ℝ) :
    ∑ i, u i^2 ≤ 25 * ∑ i, (p.op m u i)^2 := by
  have a := Equiv.sum_comp (Equiv.addRight (1:ZMod m)) (fun i => u i ^ 2)
  have b : ∑ i, u (i-1)^2 = ∑ i, u i^2 := Equiv.sum_comp (Equiv.subRight (1:ZMod m)) (fun i => u i ^ 2)
  have e := sum_le_sum (s := Finset.univ) (fun i _ => p.row_bound u i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at e
  simp only [Equiv.coe_addRight] at a
  linarith

end Stencil
end KSVacuum.Uneven
