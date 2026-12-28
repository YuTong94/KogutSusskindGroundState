import KSVacuum.LinkProjection
import KSVacuum.PolarIsometry

/-!
# One-link conversion from tapered trial functions

Only a uniform approximation and a Casimir bound are required of
the trial functions. Projection and the polar step are constructed.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace KSVacuum.Physical.Tensor
open Haar Poly Initialization

variable {N n : ℕ} {hn : 0 < N} {e : Edge N}

theorem one_tail (u : Single) (v : States hn .full) (h : v.val = liftOne e u) (n : ℕ) :
    ((n:ℝ)/2)^2 * ‖u - (subspace n).starProjection u‖^2 ≤ casimir v := by
  have t := spin_bound hn .full n v
  apply le_trans _ ((le_add_of_nonneg_left (casimir_nonneg _)).trans t)
  rw [← (liftOne e).norm_map,map_sub,one_projection,← h,embed_projection n v]
  exact le_rfl

theorem one_close (f u : Single) (v : States hn .full) (h : v.val = liftOne e u)
    {ε η : ℝ} (hn' : 0 < n) (hη : 0 ≤ η)
    (hc : ‖f-u‖ ≤ ε) (hb : casimir v ≤ ((n:ℝ)/2)^2 * η^2) :
    ‖f - (subspace n).starProjection f‖ ≤ ε+η := by
  have p : ‖u - (subspace n).starProjection u‖ ≤ η :=
    le_of_sq_le_sq ((mul_le_mul_iff_right₀ (by positivity : 0 < ((n:ℝ)/2)^2)).mp
      ((one_tail u v h n).trans hb)) hη
  have q := (subspace n)ᗮ.norm_starProjection_apply_le (f-u)
  rw [Submodule.starProjection_orthogonal_val,map_sub] at q
  rw [show f - (subspace n).starProjection f =
    ((f-u) - ((subspace n).starProjection f - (subspace n).starProjection u)) +
      (u - (subspace n).starProjection u) by abel]
  exact (norm_add_le _ _).trans (add_le_add (q.trans hc) p)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def Taper (hn : 0 < N) (e : Edge N) (n : ℕ) (ε η : ℝ) (f : E →ₗᵢ[ℂ] Single) :=
  ∀ x : E, ∃ (u : Single) (v : States hn .full), v.val = liftOne e u ∧
    ‖f x - u‖ ≤ ε*‖x‖ ∧ casimir v ≤ ((n:ℝ)/2)^2 * (η*‖x‖)^2

theorem polar_conversion (f : E →ₗᵢ[ℂ] Single) {ε η : ℝ}
    (hn' : 0 < n) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hs : ε+η < 1)
    (h : Taper hn e n ε η f) :
    ∃ U : E →ₗᵢ[ℂ] subspace n, ∀ x, ‖f x - (U x).val‖ ≤ 2*(ε+η)*‖x‖ := by
  apply Polar.replace ((subspace n).orthogonalProjectionOnto.toLinearMap.comp f.toLinearMap)
    f (subspace n).subtypeₗᵢ (add_nonneg hε hη) hs
  intro x
  obtain ⟨u,v,k,b,t⟩ := h x
  rw [add_mul]
  exact one_close _ _ _ k hn' (mul_nonneg hη (norm_nonneg x)) b t

end KSVacuum.Physical.Tensor
