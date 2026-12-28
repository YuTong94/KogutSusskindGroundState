import KSVacuum.NeumannMinima

/-!
# Varying remote pins in a common box with a uniform Hessian row bound
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
variable {i : I} {R : ℝ}

/-- Agreement of the underlying coordinate values closer than D. -/
def Outside (G : Hessian.Grid I) (D : ℝ) (i : I) (x y : I → ℝ) :=
  ∀ j, G.d i j < D → x j = y j

omit [DecidableEq I] [Fintype I] in
theorem Outside.distance {x y : I → ℝ} (a : Outside G D i x y) (j k : I) (h : x k ≠ y k) :
    max (D-G.d i j) 0 ≤ G.d j k := by
  have l : D ≤ G.d i k := le_of_not_gt fun z => h (a k z)
  exact max_le (by linarith [G.tri i j k]) (G.nonneg j k)

omit [DecidableEq I] [Fintype I] in
theorem weighted_coord {x y : I → ℝ} (a : Outside G D i x y)
    (hr : 0 ≤ R) (ha : 0 ≤ α) (d : ∀ k, |y k - x k| ≤ R) (j k : I) :
    |y k - x k| ≤ R * exp (-α * max (D-G.d i j) 0) * exp (α*G.d j k) := by
  by_cases e : x k = y k
  · rw [e, sub_self, abs_zero]
    positivity
  rw [mul_assoc, ← exp_add]
  apply (d k).trans
  apply le_mul_of_one_le_right hr
  apply one_le_exp
  linarith only [mul_le_mul_of_nonneg_left (a.distance j k e) ha]

theorem Regular.gradient_remote (h : Regular B P G α c M)
    {x y : I → ℝ} (hx : x ∈ B.carrier) (hy : y ∈ B.carrier)
    (a : Outside G D i x y) (hr : 0 ≤ R) (d : ∀ k, |y k - x k| ≤ R) :
    Remote G α (R*M) D i (fun j => P.A j y - P.A j x) := by
  intro j
  have e := Cube.segment (f := fun t => P.A j (x+t • (y-x)))
    (D := R * M * exp (-α * max (D-G.d i j) 0))
    (fun t _ => P.along x (y-x) j t) (by
      intro t ht
      let z := x + t • (y - x)
      have hz : z ∈ B.carrier := (convex_Icc B.lo B.hi).add_smul_sub_mem hx hy ht
      have k := h z hz
      let b := R * exp (-α * max (D-G.d i j) 0)
      have hb : 0 ≤ b := mul_nonneg hr (exp_pos _).le
      rw [show R * M * exp (-α * max (D-G.d i j) 0) = b*M by unfold b; ring]
      apply le_trans _ (mul_le_mul_of_nonneg_left (k.localize.1 j) hb)
      rw [Cube.Matrix.act, mul_sum]
      apply (abs_sum_le_sum_abs ..).trans
      refine sum_le_sum fun m _ => ?_
      rw [abs_mul, Pi.sub_apply, ← mul_assoc b, mul_comm (b * _)]
      exact mul_le_mul_of_nonneg_left (weighted_coord a hr k.exponent.le d j m)
        (abs_nonneg _))
  simpa using e

omit [DecidableEq I] [Fintype I] in
theorem Remote.add {u v : I → ℝ} {A : ℝ} (h : Remote G α C D i u)
    (e : Remote G α A D i v) : Remote G α (C+A) D i (u+v) := by
  intro j
  rw [Pi.add_apply, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h j) (e j))

end KSVacuum.Neumann
