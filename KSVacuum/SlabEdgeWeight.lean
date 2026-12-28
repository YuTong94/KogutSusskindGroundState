import KSVacuum.SlabBlockWeight

/-!
# Cost of conjugating a forward difference at physical spacing 1/k
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {ω : ZMod N × ZMod N → ℝ} {σ : ZMod m × ZMod m → ℝ} {β : ℝ}

def Edge (k : ℕ) (ω : ZMod N × ZMod N → ℝ) (β : ℝ) :=
  ∀ x y, (PlaneGrid N).dist x y ≤ 1 → |ω x - ω y| ≤ β / k

omit [NeZero N] in
theorem Edge.neg (e : Edge k ω β) : Edge k (-ω) β := by
  intro x y h
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact e x y h

theorem one_step (i : ZMod N) : (Hessian.Grid.cycle N).dist i (i+1) ≤ 1 := by
  rw [Hessian.Grid.sym]
  change (i+1-i).valMinAbs.natAbs ≤ 1
  rw [add_sub_cancel_left]
  simpa using reduction_dist (N := N) 1

omit [NeZero m] [NeZero N] in
theorem scaled_diff (hk : 0 < k) (hu : β ≤ 1)
    {s t : ℝ} (h : |s-t| ≤ β/k) (x y : ℂ) :
    ‖(exp s:ℂ)*(k * ((exp (-t):ℂ)*y-(exp (-s):ℂ)*x)) - k*(y-x)‖ ≤ 2*β*‖y‖ := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have q : β/k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have z : (exp s:ℂ)*(exp (-s):ℂ) = 1 := by rw [← Complex.ofReal_mul,← exp_add]; simp
  rw [show (exp s:ℂ)*(k * ((exp (-t):ℂ)*y-(exp (-s):ℂ)*x)) - k*(y-x) =
    (k:ℂ)*((exp s:ℂ)*(exp (-t):ℂ)-1)*y by linear_combination -(k:ℂ)*x*z,
    norm_mul,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (coefficient_shift h q)
    (Nat.cast_nonneg k)).trans_eq (by field_simp)

theorem shift_norm (x : Nodes N) (y : ZMod N × ZMod N) :
    ∑ i, ‖x (i + y)‖^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ => rfl

end KSVacuum.Uneven.Slab
