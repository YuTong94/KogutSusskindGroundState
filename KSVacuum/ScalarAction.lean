import KSVacuum.MixedEnergy
import KSVacuum.OrbitCalculus

/-!
# Continuous real multipliers on the physical Hilbert space
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {j : Sector}

abbrev Scalar (N : ℕ) := C(Config N,ℝ)

namespace Scalar
variable (f g : Scalar N) (v w : Hilbert N)


def mult : Multiplier (Config N) ‖f‖ :=
  ⟨f,f.continuous.measurable,fun U => f.norm_coe_le_norm U⟩

def action (f : Scalar N) : Hilbert N →L[ℂ] Hilbert N := (mult f).op (law N)

theorem value : ∀ᵐ U ∂law N, action f v U = (f U : ℂ) * v U := (mult f).value v

theorem symm : ⟪action f v,w⟫_ℂ = ⟪v,action f w⟫_ℂ := (mult f).symmetric (law N) v w

theorem norm_bound : ‖action f v‖ ≤ ‖f‖ * ‖v‖ := (mult f).bounded v

theorem action_add : action (f+g) v = action f v + action g v := by
  apply Lp.ext
  filter_upwards [value (f+g) v,value f v,value g v,Lp.coeFn_add (action f v) (action g v)]
    with U a b c d
  rw [a,d,Pi.add_apply,b,c,add_apply,Complex.ofReal_add,add_mul]

theorem action_scale (c : ℝ) : action (c • f) v = c • action f v := by
  apply Lp.ext
  filter_upwards [value (c • f) v,value f v,Lp.coeFn_smul c (action f v)] with U a b d
  rw [a,d,Pi.smul_apply,b,smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,
    Complex.real_smul]

theorem action_mul : action (f*g) v = action f (action g v) := by
  apply Lp.ext
  filter_upwards [value (f*g) v,value f (action g v),value g v] with U a b c
  rw [a,b,c,mul_apply,Complex.ofReal_mul,mul_assoc]

theorem commute : action f (action g v) = action g (action f v) := by
  rw [← action_mul,mul_comm,action_mul]

theorem commute_mult {B : ℝ} (z : Multiplier (Config N) B) :
    action f (z.op (law N) v) = z.op (law N) (action f v) := by
  apply Lp.ext
  change ⇑(action f (z.act v)) =ᵐ[law N] ⇑(z.act (action f v))
  filter_upwards [value f (z.act v),z.value (action f v),z.value v,value f v] with U a b c d
  rw [a,b,c,d,mul_left_comm]

def linear (N : ℕ) : Scalar N →ₗ[ℝ] Hilbert N →L[ℝ] Hilbert N where
  toFun f := (action f).restrictScalars ℝ
  map_add' f g := ContinuousLinearMap.ext fun v => action_add f g v
  map_smul' c f := ContinuousLinearMap.ext fun v => action_scale f v c

def bilinear (N : ℕ) : Scalar N →L[ℝ] Hilbert N →L[ℝ] Hilbert N :=
  (linear N).mkContinuous 1 (fun f => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_bound f))

def onReal (f : Scalar N) : RealSpace N →L[ℝ] RealSpace N :=
  (realPart N).comp (((action f).restrictScalars ℝ).comp (includeReal N))

theorem real_action (a : RealSpace N) :
    includeReal N (onReal f a) = action f (includeReal N a) := by
  apply Lp.ext
  have e : ∀ᵐ U ∂law N, onReal f a U = (action f (includeReal N a) U).re :=
    Complex.reCLM.coeFn_compLp _
  filter_upwards [real_value (onReal f a),e,value f (includeReal N a),real_value a] with U h k t u
  rw [h,k,t,u,← Complex.ofReal_mul,Complex.ofReal_re]

end Scalar
end KSVacuum.Physical
