import KSVacuum.SlabEdgeWeight

/-!
# One set of spatial weights for every time symbol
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

theorem shift_cost (x : Nodes N) (z : Fields N) (y : ZMod N × ZMod N) (a : Fin 3)
    (d : ∀ i, ‖z (a,i)‖ ≤ 2*β*‖x (i+y)‖) :
    ∑ i, ‖z (a,i)‖^2 ≤ (2*β)^2*‖x‖^2 := by
  rw [← shift_norm x y,mul_sum]
  exact sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (d i) 2).trans_eq (mul_pow ..)

theorem gradient_change (hk : 0 < k) (e : Edge k ω β) (hp : 0 ≤ β) (hu : β ≤ 1)
    (D : ℂ) :
    Changes (exponential ω)
      (exponential (fun i : Fin 3 × ZMod N × ZMod N => ω i.2)) (G k D N) (24*β) := by
  intro x
  let z := conjugated (exponential ω)
    (exponential (fun i : Fin 3 × ZMod N × ZMod N => ω i.2)) (G k D N) x - G k D N x
  have a (i : ZMod N × ZMod N) : ‖z (0,i)‖ ≤ 2*β*‖x (i+(1,0))‖ := by
    have h : (PlaneGrid N).dist i (i.1+1,i.2) ≤ 1 := max_le (one_step _)
      (by rw [Hessian.Grid.self]; decide)
    rw [show i+(1,0) = (i.1+1,i.2) by ext <;> simp]
    exact scaled_diff hk hu (e _ _ h) (x i) _
  have b (i : ZMod N × ZMod N) : ‖z (1,i)‖ ≤ 2*β*‖x (i+(0,1))‖ := by
    have h : (PlaneGrid N).dist i (i.1,i.2+1) ≤ 1 := max_le
      (by rw [Hessian.Grid.self]; decide) (one_step _)
    rw [show i+(0,1) = (i.1,i.2+1) by ext <;> simp]
    exact scaled_diff hk hu (e _ _ h) (x i) _
  have u (i : ZMod N × ZMod N) : z (2,i) = 0 := by
    change (exp (ω i):ℂ)*(D*((exp (-ω i):ℂ)*x i)) - D*x i = 0
    rw [mul_left_comm, ← mul_assoc (exp (ω i):ℂ),← Complex.ofReal_mul,← exp_add]
    simp
  apply le_of_sq_le_sq _ (by positivity)
  change ‖z‖^2 ≤ _
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fin.sum_univ_three,mul_pow]
  simp only [u,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,add_zero]
  apply (add_le_add (shift_cost x z (1,0) 0 a) (shift_cost x z (0,1) 1 b)).trans
  nlinarith only [mul_nonneg (sq_nonneg β) (sq_nonneg ‖x‖)]

theorem gradient_both (hk : 0 < k) (e : Edge k ω β) (hp : 0 ≤ β) (hu : β ≤ 1)
    (σ : ZMod m × ZMod m → ℝ) (D : ℂ) :
    Both (spatialWeight ω σ).point (spatialWeight ω σ).field (G k D N) (24*β) := by
  refine ⟨gradient_change hk e hp hu D,?_⟩
  change Changes (exponential ω).flip
    (exponential (fun i : Fin 3 × ZMod N × ZMod N => ω i.2)).flip (G k D N) (24*β)
  rw [exponential_flip,exponential_flip]
  simpa only [Pi.neg_def] using gradient_change hk e.neg hp hu D

end KSVacuum.Uneven.Slab
