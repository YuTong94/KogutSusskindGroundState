import KSVacuum.SamplingIsometry
import KSVacuum.FiniteHamiltonian

/-!
# The diagonal acts by the actual node values

Bounds for the norm and for the action on an evaluated input are
independent of the number of nodes.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Quadrature
open Physical Physical.Poly Physical.Test Haar

variable {ι : Type*} [Fintype ι] {B : ℝ}

def diagonal (z : ι → ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun i => z i * v i
    map_add' v w := by ext i; exact mul_add _ _ _
    map_smul' c v := by ext i; exact mul_left_comm _ _ _ }

theorem diagonal_at (z : ι → ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    diagonal z v i = z i * v i := rfl

theorem diagonal_symm (z : ι → ℝ) :
    (diagonal (fun i => (z i:ℂ))).toLinearMap.IsSymmetric := by
  intro v w
  rw [ContinuousLinearMap.coe_coe,PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [diagonal_at,diagonal_at,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem diagonal_bound {z : ι → ℂ} (hB : 0 ≤ B) (h : ∀ i, ‖z i‖ ≤ B) :
    ‖diagonal z‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diagonal_at,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) _) (by positivity)

theorem diagonal_diff {z y : ι → ℂ} (hB : 0 ≤ B) (h : ∀ i, ‖z i - y i‖ ≤ B) :
    ‖diagonal z - diagonal y‖ ≤ B := by
  have e : diagonal z - diagonal y = diagonal (fun i => z i - y i) := by
    ext v i
    exact (sub_mul (z i) (y i) (v i)).symm
  rw [e]
  exact diagonal_bound hB h

namespace Rule
variable {N d n k : ℕ} {hn : 0 < N} {j : Sector} (R : Rule d)
attribute [local instance] Physical.complete

def diag (z : Config N → ℂ) : R.Register N →L[ℂ] R.Register N :=
  diagonal (fun i => z (R.config i))

theorem diag_eval (f g : Functions N) :
    R.diag g (R.evaluate N f) = R.evaluate N (g*f) := by
  ext i
  rw [diag,diagonal_at,eval_at,eval_at,mul_apply,mul_left_comm]

theorem exact_pair (h : n+n ≤ d) (hk : k+n+n ≤ d) {g : Functions N} (hg : g ∈ cut N k)
    (v w : band hn j n) :
    ⟪v,sandwich (R.isometry hn j h) (R.diag g) w⟫_ℂ =
      ⟪v.val,wave N (g * recover w)⟫_ℂ := by
  rw [sandwich_right,isometry_apply,isometry_apply,diag_eval,
    R.inner_exact (recover_mem v) (cut_mul hg (recover_mem w)) hk,recover_wave]

end Rule
end KSVacuum.Quadrature
