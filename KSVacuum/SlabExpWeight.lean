import KSVacuum.SlabKernelWeights

/-!
# Positive diagonal weights and their specialization to the saddle variables
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {I J : Type} [Fintype I] [Fintype J]
open scoped InnerProductSpace ComplexConjugate
open LinearMap

def scaleMap (ω : I → ℝ) : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I where
  toFun x := WithLp.toLp 2 fun i => (exp (ω i):ℂ) * x i
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' z x := by ext i; exact mul_left_comm _ _ _

def exponential (ω : I → ℝ) : Weight (EuclideanSpace ℂ I) where
  up := scaleMap ω
  down := scaleMap (-ω)
  up_down x := by
    ext i
    change (exp (ω i):ℂ) * ((exp (-ω i):ℂ)*x i) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, ← exp_add, add_neg_cancel, exp_zero,
      Complex.ofReal_one,one_mul]
  down_up x := by
    ext i
    change (exp (-ω i):ℂ) * ((exp (ω i):ℂ)*x i) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, ← exp_add, neg_add_cancel, exp_zero,
      Complex.ofReal_one,one_mul]
  dual x y := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    change ⟪(exp (ω i):ℂ) * x i,(exp (-ω i):ℂ)*y i⟫_ℂ = _
    rw [RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,
      ← Complex.ofReal_mul, ← exp_add, neg_add_cancel, exp_zero,Complex.ofReal_one,one_mul]

theorem exponential_flip (ω : I → ℝ) : (exponential ω).flip = exponential (-ω) := by
  unfold Weight.flip exponential
  simp only [neg_neg]

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
open Hessian

def spatialWeight (ω : ZMod N × ZMod N → ℝ) (σ : ZMod m × ZMod m → ℝ) :
    Weighting N m :=
  ⟨exponential ω,exponential (fun x => ω x.2),exponential σ,exponential (fun x => σ x.2)⟩

theorem spatial_aligned (ω : ZMod N × ZMod N → ℝ) (σ : ZMod m × ZMod m → ℝ) :
    Aligned (spatialWeight ω σ).point (spatialWeight ω σ).field :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end KSVacuum.Uneven.Slab
