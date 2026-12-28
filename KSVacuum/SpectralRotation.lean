import KSVacuum.ModeWeights
import KSVacuum.MehlerRing

/-!
# Orthogonal symmetries respect all weights of the normal frequencies
-/

noncomputable section
open Finset Real LinearMap
open scoped InnerProductSpace
namespace KSVacuum.Oscillator.Mesh

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ)

variable (O : E →ₗᵢ[ℝ] E) {T : E →ₗ[ℝ] E}

theorem exchange [FiniteDimensional ℝ E] (h : T.IsSymmetric)
    (hk : ∀ u, ⟪O u,T (O u)⟫_ℝ = ⟪u,T u⟫_ℝ) (u : E) : T (O u) = O (T u) := by
  have s : Function.Surjective O := LinearMap.surjective_of_injective
    (f := O.toLinearMap) O.injective
  apply ext_inner_left ℝ
  intro y
  obtain ⟨v,rfl⟩ := s y
  rw [O.inner_map_map]
  have e := hk (u+v)
  have a (x z : E) : ⟪x,T z⟫_ℝ = ⟪z,T x⟫_ℝ :=
    (h x z).symm.trans (real_inner_comm _ _)
  simp only [map_add,inner_add_left,inner_add_right,hk,a u v,a (O u) (O v)] at e
  linarith only [e]

theorem spectral_scale {d : ι → ℝ} (h : T.IsSymmetric)
    (he : ∀ i, T (b i) = d i • b i) (hk : ∀ u, T (O u) = O (T u))
    (hw : ∀ i j, d i = d j → w i = w j) (u : E) :
    scale b w (O u) = O (scale b w u) := by
  rw [← b.sum_repr u,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul,map_smul,map_smul,scale_mode,map_smul]
  apply congrArg (_ • ·)
  apply ext_inner_left ℝ
  intro z
  rw [← b.sum_repr z,sum_inner,sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_left,← scale_symm,scale_mode,real_inner_smul_left,
    real_inner_smul_right]
  have k := h (b j) (O (b i))
  rw [he,hk,he,map_smul,real_inner_smul_left,real_inner_smul_right] at k
  by_cases a : ⟪b j,O (b i)⟫_ℝ = 0
  · simp only [a,mul_zero]
  · rw [hw j i (mul_right_cancel₀ a k)]

def expand (b : OrthonormalBasis ι ℝ E) (x : ι → ℝ) := ∑ i, x i • b i

def induced (b : OrthonormalBasis ι ℝ E) (O : E →ₗᵢ[ℝ] E) (x : ι → ℝ) :=
  fun i => ⟪O (expand b x),b i⟫_ℝ

theorem expand_coeff (x : ι → ℝ) (i : ι) : ⟪expand b x,b i⟫_ℝ = x i := by
  classical
  rw [expand,sum_inner]
  simp [real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

theorem respects {d : ι → ℝ} (h : T.IsSymmetric)
    (he : ∀ i, T (b i) = d i • b i) (hk : ∀ u, T (O u) = O (T u))
    (hw : ∀ i j, d i = d j → w i = w j) :
    Mehler.Preserves w (induced b O) := by
  intro f x
  have a := spectral_scale b (fun i => f (w i)) O h he hk
    (fun i j e => congrArg f (hw i j e)) (expand b x)
  have k := congrArg (fun v => ⟪O (expand b x),v⟫_ℝ) a
  simpa only [O.inner_map_map,scale_form,averageFreq,expand_coeff,induced] using k

end KSVacuum.Oscillator.Mesh
