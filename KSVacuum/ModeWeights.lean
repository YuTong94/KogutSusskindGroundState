import KSVacuum.MehlerScalar

/-!
# Real diagonal operators in arbitrary coordinates
-/

noncomputable section
open Finset Real LinearMap
open scoped InnerProductSpace
namespace KSVacuum.Oscillator.Mesh

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ)

def scale : E →ₗ[ℝ] E where
  toFun u := ∑ i, (w i * ⟪b i,u⟫_ℝ) • b i
  map_add' _ _ := by simp only [inner_add_right,mul_add,add_smul,sum_add_distrib]
  map_smul' c u := by
    rw [smul_sum]
    exact sum_congr rfl fun _ _ => by
      rw [real_inner_smul_right,RingHom.id_apply,smul_smul,mul_left_comm]

theorem scale_pair (u v : E) :
    ⟪u,scale b w v⟫_ℝ = ∑ i, w i * (⟪u,b i⟫_ℝ * ⟪v,b i⟫_ℝ) := by
  change ⟪u,∑ i, (w i * ⟪b i,v⟫_ℝ) • b i⟫_ℝ = _
  rw [inner_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_right,real_inner_comm (b i) v]; ring

theorem scale_form (u : E) : ⟪u,scale b w u⟫_ℝ = averageFreq b w u := by
  simp only [scale_pair,averageFreq,sq]

theorem scale_symm : (scale b w).IsSymmetric := by
  intro u v
  rw [real_inner_comm,scale_pair,scale_pair]
  exact sum_congr rfl fun _ _ => by rw [mul_comm (inner ℝ v _)]

theorem scale_mode (i : ι) : scale b w (b i) = w i • b i := by
  classical
  simp only [scale,coe_mk,AddHom.coe_mk,OrthonormalBasis.inner_eq_ite]
  simp [mul_ite,ite_smul]

theorem scale_coeff (i : ι) (u : E) :
    ⟪scale b w u,b i⟫_ℝ = w i * ⟪u,b i⟫_ℝ := by
  rw [scale_symm,scale_mode,real_inner_smul_right]

theorem scale_inverse (hw : ∀ i, w i ≠ 0) (u : E) :
    scale b (fun i => (w i)⁻¹) (scale b w u) = u := by
  rw [← b.sum_repr u,map_sum,map_sum]
  simp only [map_smul,scale_mode,smul_smul,mul_assoc,mul_inv_cancel₀ (hw _),mul_one]

theorem mode_pair {T : E →ₗ[ℝ] E} (h : T.IsSymmetric)
    (he : ∀ i, T (b i) = w i • b i) (u v : E) :
    ⟪u,T v⟫_ℝ = ∑ i, w i * (⟪u,b i⟫_ℝ * ⟪v,b i⟫_ℝ) := by
  rw [← b.sum_inner_mul_inner u (T v)]
  refine sum_congr rfl fun i _ => ?_
  rw [← h, he,real_inner_smul_left,real_inner_comm (b i) v]
  ring

theorem mode_form {T : E →ₗ[ℝ] E} (h : T.IsSymmetric)
    (he : ∀ i, T (b i) = w i • b i) (u : E) :
    ⟪u,T u⟫_ℝ = averageFreq b w u := by
  simp only [mode_pair b w h he,averageFreq,sq]

theorem cosh_average {z : ℝ} {u : E} (hu : ‖u‖ = 1)
    (hz : averageFreq b (fun i => cosh (w i)) u ≤ cosh z) :
    ∑ i, w i^2 * ⟪u,b i⟫_ℝ^2 ≤ z^2 := by
  let s := ∑ i, w i^2 * ⟪u,b i⟫_ℝ^2
  have hs : 0 ≤ s := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := cosh_jensen w (fun i => ⟪u,b i⟫_ℝ^2) (fun i => sq_nonneg _)
    (by rw [parseval,hu,one_pow]) (sq_sqrt hs)
  have e := cosh_le_cosh.mp (h.trans hz)
  have k : |√s| ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,sq_abs,sq_sqrt hs] at k
  exact k

end KSVacuum.Oscillator.Mesh
