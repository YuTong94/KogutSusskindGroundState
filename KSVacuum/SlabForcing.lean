import KSVacuum.SlabColumnMass

/-!
# The physical force, with the gauge penalty eliminated at stationarity
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}

def physicalForce (g f : AxisMap k) (N m : ℕ) [NeZero N] [NeZero m] :
    Fields m →ₗ[ℂ] Fields N := -adjoint (L g f N m)

theorem force_eq (b : Fields m) :
    adjoint (A k D c t N) (A k D c t N (minimizer h p' a b)) =
      physicalForce g f N m (solve h p' a (0,b,0)).2.1 := by
  let s := solve h p' a (0,b,0)
  have e : saddle g f D c t N m (s.1,s.2.1,s.2.2) = (0,b,0) := solve_eq h p' a _
  have w := (equations e).1
  rw [row,no_penalty h p' e,map_zero,add_zero] at w
  exact eq_neg_of_add_eq_zero_left w

omit [NeZero m] in
theorem kernel_pulse (g f : AxisMap k) (a r : Fin 3) (x : ZMod N × ZMod N)
    (i : ZMod m × ZMod m) :
    L g f N m (pulse (a,x)) (r,i) =
      if r = a then (kernel2 g f (decide (a = 0)) (decide (a = 1)) i x:ℂ) else 0 := by
  rw [L_kernel]
  by_cases p : r = a
  · subst r
    simp [pulse,EuclideanSpace.single,PiLp.single_apply]
  simp [pulse,EuclideanSpace.single,p]

theorem force_at (g f : AxisMap k) (u : Fields m) (a : Fin 3) (x : ZMod N × ZMod N) :
    physicalForce g f N m u (a,x) =
      -∑ i, (kernel2 g f (decide (a = 0)) (decide (a = 1)) i x:ℂ) * u (a,i) := by
  rw [← pulse_inner,physicalForce,LinearMap.neg_apply,inner_neg_right,adjoint_inner_right,
    PiLp.inner_apply,Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · simp only [RCLike.inner_apply,kernel_pulse,ite_true,Complex.conj_ofReal]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ => mul_comm _ _)
  · intro b _ q
    simp [kernel_pulse,q]
  simp

theorem force_norm (g f : AxisMap k) (u : Fields m) (a : Fin 3) (x : ZMod N × ZMod N) :
    ‖physicalForce g f N m u (a,x)‖ ≤
      ∑ i, kernel2 g f (decide (a = 0)) (decide (a = 1)) i x * ‖u (a,i)‖ := by
  rw [force_at,norm_neg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (kernel2_nonneg ..)]

end KSVacuum.Uneven.Slab
