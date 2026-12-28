import KSVacuum.OrthonormalSum
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Polar isometry for the projected columns

Diagonalize the Gram operator. A uniform lower norm bound rules out
zero singular values, so only normalization on the range is needed.
-/

noncomputable section
open Module LinearMap Finset
open scoped InnerProductSpace
namespace KSVacuum.Initialization.Polar

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : E →ₗ[ℂ] F) {δ : ℝ}

theorem gram : (adjoint A ∘ₗ A).IsSymmetric := by
  intro x y
  rw [comp_apply,comp_apply,adjoint_inner_left,adjoint_inner_right]

def right : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E := (gram A).eigenvectorBasis rfl

variable (i j : Fin (finrank ℂ E))

def singular := ‖A (right A i)‖

def left := (singular A i : ℂ)⁻¹ • A (right A i)

def Near (δ : ℝ) := ∀ x, |‖A x‖ - ‖x‖| ≤ δ*‖x‖

theorem Near.interval (h : Near A δ) : |singular A i - 1| ≤ δ := by
  have e := h (right A i)
  rw [(right A).norm_eq_one,mul_one] at e
  exact e

theorem Near.pos (h : Near A δ) (hd : δ < 1) : 0 < singular A i := by
  have a := (abs_le.mp (Near.interval A i h)).1
  linarith

theorem images_orthogonal (h : i ≠ j) :
    ⟪A (right A i),A (right A j)⟫_ℂ = 0 := by
  rw [← adjoint_inner_right]
  change ⟪right A i,(adjoint A ∘ₗ A) (right A j)⟫_ℂ = _
  rw [show (adjoint A ∘ₗ A) (right A j) =
    ((gram A).eigenvalues rfl j : ℂ) • right A j from (gram A).apply_eigenvectorBasis rfl j,
    inner_smul_right,orthonormal_iff_ite.mp (right A).orthonormal,ite_eq_right h,mul_zero]

theorem Near.columns (h : Near A δ) (hd : δ < 1) : Orthonormal ℂ (left A) := by
  constructor
  · intro t
    rw [left,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Near.pos A t h hd)]
    exact inv_mul_cancel₀ (Near.pos A t h hd).ne'
  intro t j ht
  rw [left,left,inner_smul_left,inner_smul_right,images_orthogonal A t j ht,mul_zero,mul_zero]

theorem Near.factor (h : Near A δ) (hd : δ < 1) :
    A (right A i) = (singular A i : ℂ) • left A i := by
  have p : (singular A i:ℂ) ≠ 0 := by exact_mod_cast (Near.pos A i h hd).ne'
  rw [left,smul_smul,mul_inv_cancel₀ p,one_smul]

end KSVacuum.Initialization.Polar
