import KSVacuum.HopfVariation
import KSVacuum.TensorError
import KSVacuum.PolarIsometry

/-!
# Normalized evaluation and decoding on the common one-link space
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {M n N : ℕ} [NeZero M]

abbrev Grid (M : ℕ) := EuclideanSpace ℂ (Label M)
abbrev Ambient (M : ℕ) := Lp ℂ 2 (law M)

def weight (M : ℕ) := Real.sqrt ((1/(M:ℝ))^3)

theorem weight_pos (M : ℕ) [NeZero M] : 0 < weight M := by
  have e := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold weight
  positivity

omit [NeZero M] in
theorem weight_sq (i : Label M) : weight M ^ 2 = (mass M).real {i} := by
  rw [atom,weight,Real.sq_sqrt (by positivity)]

def unpack (M : ℕ) : Grid M →ₗ[ℂ] C(Label M,ℂ) where
  toFun v := ⟨fun i => (weight M:ℂ)⁻¹ * v i,continuous_of_discreteTopology⟩
  map_add' _ _ := by ext1; exact mul_add _ _ _
  map_smul' _ _ := by ext1; exact mul_left_comm _ _ _

def unscale (M : ℕ) [NeZero M] : Grid M →ₗ[ℂ] Lp ℂ 2 (mass M) :=
  (ContinuousMap.toLp 2 (mass M) ℂ).toLinearMap.comp (unpack M)

theorem unscale_ae (v : Grid M) :
    ⇑(unscale M v) =ᵐ[mass M] fun i => (weight M:ℂ)⁻¹ * v i :=
  ContinuousMap.coeFn_toLp (mass M) (unpack M v)

theorem unscale_norm (v : Grid M) : ‖unscale M v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_integral,EuclideanSpace.norm_sq_eq]
  let f (i : Label M) := ‖(weight M:ℂ)⁻¹ * v i‖^2
  have k : Continuous f := continuous_of_discreteTopology
  refine Eq.trans (b := ∫ i, f i ∂mass M) (integral_congr_ae ?_) ?_
  · filter_upwards [unscale_ae v] with i e
    rw [e]
  rw [integral_fintype (int_compact k)]
  refine sum_congr rfl fun i _ => ?_
  rw [← weight_sq,smul_eq_mul]
  dsimp only [f]
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (weight_pos _).le,mul_pow,
    inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (weight_pos M).ne'),one_mul]

def unpackIso (M : ℕ) [NeZero M] : Grid M →ₗᵢ[ℂ] Lp ℂ 2 (mass M) :=
  ⟨unscale M,unscale_norm⟩

def decode (M : ℕ) [NeZero M] : Grid M →ₗᵢ[ℂ] Ambient M :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ index_law).comp (unpackIso M)

theorem decode_ae (v : Grid M) :
    ⇑(decode M v) =ᵐ[law M] fun x => (weight M:ℂ)⁻¹ * v (index x) :=
  (Lp.coeFn_compMeasurePreserving (unscale M v) index_law).trans
    (index_law.quasiMeasurePreserving.ae_eq_comp (unscale_ae v))

end KSVacuum.Quadrature.Hopf
