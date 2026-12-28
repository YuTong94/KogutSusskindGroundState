import KSVacuum.HopfRegisters

/-!
# The sampled matrix in the original orthonormal spin coefficients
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

abbrev Coeffs (n : ℕ) := EuclideanSpace ℂ (Idx n)

def synth (n : ℕ) : Coeffs n →ₗ[ℂ] Functions₁ where
  toFun v := ∑ i, v i • phi i
  map_add' v w := by ext1; simp [add_mul,sum_add_distrib]
  map_smul' c v := by simp [smul_sum,mul_smul]

theorem synth_apply (v : Coeffs n) (q : GroupQ) :
    synth n v q = ∑ i, v i * phi i q := by simp [synth]

theorem synth_basis (i : Idx n) : synth n (EuclideanSpace.basisFun (Idx n) ℂ i) = phi i := by
  ext1 q
  simp [synth_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply]

theorem synth_mem (v : Coeffs n) : synth n v ∈ polys n := by
  change (∑ i, v i • phi i) ∈ polys n
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (v i) (phi_mem i)

theorem synth_norm (v : Coeffs n) : ‖toWave (synth n v)‖ = ‖v‖ := by
  have l : Orthonormal ℂ (fun i : Idx n => toWave (phi i)) := by
    simp_rw [phi_wave]
    exact (basis n).orthonormal.comp_linearIsometry (subspace n).subtypeₗᵢ
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖toWave (∑ i, v i • phi i)‖^2 = _
  rw [map_sum,EuclideanSpace.norm_sq_eq]
  simp only [map_smul]
  exact Initialization.synthesis_sq l v.ofLp

def exactWave (n : ℕ) : Coeffs n →ₗᵢ[ℂ] Single :=
  ⟨toWave.toLinearMap.comp (synth n),synth_norm⟩

def exactLink (M n : ℕ) [NeZero M] : Coeffs n →ₗᵢ[ℂ] Ambient M :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ sample_law).comp (exactWave n)

theorem exact_ae (v : Coeffs n) :
    ⇑(exactLink M n v) =ᵐ[law M] fun x => synth n v (sample x) := by
  have e : ⇑(exactWave n v) =ᵐ[probability] synth n v := ContinuousMap.coeFn_toLp _ _
  exact (Lp.coeFn_compMeasurePreserving (exactWave n v) sample_law).trans
    (sample_law.quasiMeasurePreserving.ae_eq_comp e)

def matrix (M n : ℕ) : Coeffs n →ₗ[ℂ] Grid M where
  toFun v := WithLp.toLp 2 fun i => (weight M:ℂ) * synth n v (node i)
  map_add' v w := by ext1; simp [mul_add]
  map_smul' c v := by ext1; simp [mul_left_comm]

omit [NeZero M] in
theorem matrix_entry (i : Label M) (j : Idx n) :
    matrix M n (EuclideanSpace.basisFun (Idx n) ℂ j) i = (weight M:ℂ) * phi j (node i) := by
  change (weight M:ℂ)*synth _ _ _ = _
  rw [synth_basis]

theorem matrix_ae (v : Coeffs n) :
    ⇑(decode M (matrix M n v)) =ᵐ[law M] fun x => synth n v (node (index x)) := by
  filter_upwards [decode_ae (matrix M n v)] with x h
  rw [h]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (weight_pos M).ne') _

end KSVacuum.Quadrature.Hopf
