import KSVacuum.LogSlope
import KSVacuum.RealGaussianVolume
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Phases for an arbitrary finite complex unitary

The finite spectrum makes the argument continuous on the spectrum even
at −1. This supplies the diagonalizing basis via a Hermitian logarithm.
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}

open scoped Matrix.Norms.L2Operator
open NormedSpace

theorem exponential_form (O : unitary (Square J)) :
    ∃ H : Square J, H.IsHermitian ∧ exp (Complex.I • H) = O.val := by
  let H := argSelfAdjoint O
  refine ⟨H.val,H.property,?_⟩
  have g : ContinuousOn (fun z => (Complex.arg z:ℂ)) (spectrum ℂ O.val) :=
    O.val.finite_spectrum.continuousOn _
  have v : Continuous (fun z : ℂ => exp (Complex.I • z)) :=
    NormedSpace.exp_continuous.comp (continuous_const_smul Complex.I)
  unfold H
  rw [argSelfAdjoint_coe,← CFC.exp_eq_normedSpace_exp (𝕜:=ℂ),← cfc_comp_smul ..,
    ← cfc_comp' (hg := v.continuousOn) (hf := g)]
  conv_rhs => rw [← cfc_id' ℂ O.val]
  apply cfc_congr
  intro z hz
  change exp (Complex.I * (z.arg:ℂ)) = z
  rw [← Complex.exp_eq_exp_ℂ,mul_comm]
  have q := Complex.norm_mul_exp_arg_mul_I z
  rw [spectrum.norm_eq_one_of_unitary O.property hz,Complex.ofReal_one,one_mul] at q
  exact q

theorem phases (O : unitary (Square J)) :
    ∃ (U : unitary (Square J)) (θ : J → ℝ),
      O.val = U.val * diagonal (fun j => wave (θ j)) * star U.val := by
  obtain ⟨H,h,e⟩ := exponential_form O
  let U := h.eigenvectorUnitary
  have u : U.val * star U.val = 1 := coe_mul_star_self U
  have g : U.val⁻¹ = star U.val := Matrix.inv_eq_right_inv u
  have l : IsUnit U.val := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse u))
  refine ⟨U,h.eigenvalues,?_⟩
  let w := (RCLike.ofReal ∘ h.eigenvalues : J → ℂ)
  have k : H = U.val * diagonal w * star U.val := h.spectral_theorem
  conv_lhs => rw [← e,k,← g,← smul_mul_assoc,← mul_smul_comm,← diagonal_smul,exp_conj _ _ l,
    exp_diagonal,Pi.exp_def,g]
  have a : (fun i => exp ((Complex.I • w) i)) = fun i => wave (h.eigenvalues i) := by
    funext i
    rw [wave,Complex.exp_eq_exp_ℂ,mul_comm]
    rfl
  rw [a]

end KSVacuum.CircleLog
