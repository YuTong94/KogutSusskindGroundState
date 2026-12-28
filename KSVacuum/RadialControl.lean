import KSVacuum.SegmentAverage

/-!
# The same gap for the averaged Hessian with uniform Lipschitz constants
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

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem radial_difference (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    Schur (radial Q x - radial Q y) (2*L*‖x-y‖) := by
  have e : G.Bound 0 (2*L*‖x-y‖) (radial Q x - radial Q y) := by
    rw [radial,radial,Hessian.integral_sub (h.regular hx) (h.regular hy)]
    apply integral_bound (A:=fun t => weighted Q x t - weighted Q y t) (fun i j => (h.regular hx i j).sub (h.regular hy i j))
    intro t ht
    have u := G.at_zero (h.lipschitz _ (h.along hx ht) _ (h.along hy ht))
    change G.Bound 0 _ (weight t • Q (t • x) - weight t • Q (t • y))
    rw [← smul_sub]
    apply (u.smul (weight_range ht).1).mono
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_assoc (2:ℝ)]
    exact mul_le_mul (weight_range ht).2 (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) ht.2) h.constant)
      (mul_nonneg h.constant (mul_nonneg ht.1 (norm_nonneg _))) (by norm_num)
  have v := e.schur
  simp only [zero_mul,exp_zero,one_mul] at v
  exact v

theorem average : Family G α c (2*M) V k R (2*L) (radial Q) :=
  ⟨h.radius,h.volume,mul_nonneg (by norm_num) h.constant,h.geometry,
    fun _ hx => h.local_radial hx,fun _ hx => h.sym_radial hx,
    fun _ hx _ hy => h.radial_difference hx hy⟩

end Family
end KSVacuum.Hessian
