import KSVacuum.ChannelSpectrum

/-!
# Derivative and divergence weights in the Fourier norm
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero N]

theorem modes_variation (k : ℕ) (D : ℂ) (u : Channels N) :
    ∑ i, ∑ j, momentum (symbol k D i j) ^ 2 * square (modes N u i j) =
      (N:ℝ)^2 * variation k u := by
  have z (i j : ZMod N) : momentum (symbol k D i j) ^ 2 * square (modes N u i j) =
      square (modes N (partialX k u) i j) + square (modes N (partialY k u) i j) := by
    rw [momentum_sq,add_mul,mode_x,mode_y,square_smul,square_smul]
    rfl
  simp only [z,sum_add_distrib,modes_size,variation,volume,partialX,partialY,mul_add]

theorem modes_total (k : ℕ) (D : ℂ) (u : Channels N) :
    ∑ i, ∑ j, square (symbol k D i j) * square (modes N u i j) =
      (N:ℝ)^2 * (variation k u + ‖D‖^2 * volume u) := by
  have z (i j : ZMod N) : square (symbol k D i j) =
      momentum (symbol k D i j)^2 + ‖D‖^2 := by rw [momentum_sq]; rfl
  simp only [z,add_mul,sum_add_distrib,← mul_sum,modes_variation,modes_size]
  ring

def divergence (k : ℕ) (D : ℂ) (N : ℕ) [NeZero N] : Channels N →ₗ[ℂ] CPlane N where
  toFun u := (spectrum N).symm fun i j => dot (symbol k D i j) (modes N u i j)
  map_add' u v := by
    rw [← map_add]
    apply congrArg (spectrum N).symm
    funext i j
    simp only [modes_add,Pi.add_apply,dot]
    ring
  map_smul' a u := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg (spectrum N).symm
    funext i j
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,dot]
    ring

theorem spectrum_divergence (k : ℕ) (D : ℂ) (u : Channels N) :
    spectrum N (divergence k D N u) = fun i j => dot (symbol k D i j) (modes N u i j) :=
  LinearEquiv.apply_symm_apply _ _

theorem divergence_bound (k : ℕ) (D : ℂ) (u : Channels N) :
    weight (divergence k D N u) ≤ variation k u + ‖D‖^2 * volume u := by
  have hn := NeZero.pos N
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  rw [← parseval,← modes_total,spectrum_divergence]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => dot_bound _ _

end KSVacuum.Uneven.Slab
