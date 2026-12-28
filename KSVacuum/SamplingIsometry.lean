import KSVacuum.TensorQuadrature
import KSVacuum.ConcreteCutoff

/-!
# The square-root weighted evaluation isometry

The map acts on the original L² spin subspace. Evaluating an arbitrary
representative would be ambiguous, so first recover the unique
continuous representative of the band vector.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Quadrature
open Physical Physical.Poly Physical.Test Haar

variable {N d n k : ℕ} {hn : 0 < N} {j : Sector}

theorem represents (v : band hn j n) :
    ∃ f : Functions N, f ∈ cut N n ∧ wave N f = v.val := v.property.1

def recover (v : band hn j n) := (represents v).choose

theorem recover_mem (v : band hn j n) : recover v ∈ cut N n := (represents v).choose_spec.1

theorem recover_wave (v : band hn j n) : wave N (recover v) = v.val :=
  (represents v).choose_spec.2

def continuousRep (hn : 0 < N) (j : Sector) (n : ℕ) : band hn j n →ₗ[ℂ] Functions N where
  toFun := recover
  map_add' v w := wave_injective N (by rw [map_add,recover_wave,recover_wave,recover_wave]; rfl)
  map_smul' c v := wave_injective N (by rw [map_smul,recover_wave,recover_wave]; rfl)

namespace Rule
variable (R : Rule d)

abbrev Register (R : Rule d) (N : ℕ) := EuclideanSpace ℂ (R.Label N)

def evaluate (N : ℕ) : Functions N →ₗ[ℂ] R.Register N where
  toFun f := WithLp.toLp 2 fun i => (Real.sqrt (R.mass i):ℂ) * f (R.config i)
  map_add' f g := by ext i; exact mul_add _ _ _
  map_smul' c f := by ext i; exact mul_left_comm _ _ _

theorem eval_at (f : Functions N) (i : R.Label N) :
    R.evaluate N f i = (Real.sqrt (R.mass i):ℂ) * f (R.config i) := rfl

theorem eval_inner (f g : Functions N) :
    ⟪R.evaluate N f,R.evaluate N g⟫_ℂ = R.sample (g * star f) := by
  rw [PiLp.inner_apply,sample]
  refine sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply,eval_at,eval_at,map_mul,Complex.conj_ofReal,mul_apply]
  have e : (Real.sqrt (R.mass i):ℂ)^2 = (R.mass i:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (R.mass_pos i).le]
  change _ = _ * (_ * conj (f (R.config i)))
  linear_combination (g (R.config i) * conj (f (R.config i))) * e

theorem inner_exact {f g : Functions N} (hf : f ∈ cut N n) (hg : g ∈ cut N k) (h : k+n ≤ d) :
    ⟪R.evaluate N f,R.evaluate N g⟫_ℂ = ⟪wave N f,wave N g⟫_ℂ := by
  rw [eval_inner,← R.integrate (cut_mono h (cut_mul hg (cut_star hf))),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_value f,wave_value g] with U a b
  rw [a,b,RCLike.inner_apply]
  rfl

def isometry (hn : 0 < N) (j : Sector) (h : n+n ≤ d) : band hn j n →ₗᵢ[ℂ] R.Register N :=
  ((R.evaluate N).comp (continuousRep hn j n)).isometryOfInner fun v w => by
    change ⟪R.evaluate N (recover v),R.evaluate N (recover w)⟫_ℂ = _
    rw [R.inner_exact (recover_mem v) (recover_mem w) h,recover_wave,recover_wave]
    rfl

theorem isometry_apply (h : n+n ≤ d) (v : band hn j n) :
    R.isometry hn j h v = R.evaluate N (recover v) := rfl

end Rule
end KSVacuum.Quadrature
