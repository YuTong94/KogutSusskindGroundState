import KSVacuum.PWEntries

/-!
# Phase cancellation for left and right Haar rotations
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Measurement.Fourier Quadrature
local notation "χ" => Measurement.Fourier.turn

def matrixQ (z w : ℂ) (h : ‖z‖^2+‖w‖^2 = 1) : GroupQ :=
  Haar.unit ⟨z.re,z.im,w.re,w.im⟩ (by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply] at h
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Hopf.norm_components,one_pow]
    simp only
    linarith only [h])

theorem matrix_A (z w : ℂ) (h : ‖z‖^2+‖w‖^2 = 1) : A (matrixQ z w h) = z := rfl
theorem matrix_B (z w : ℂ) (h : ‖z‖^2+‖w‖^2 = 1) : B (matrixQ z w h) = w := rfl

def torus (x : ℝ) := matrixQ (χ x) 0 (by simp [norm_turn])

theorem torus_A (x : ℝ) : A (torus x) = χ x := rfl
theorem torus_B (x : ℝ) : B (torus x) = 0 := rfl

def shift (i : Bool) (x : ℝ) (q : GroupQ) := if i then torus x*q else q*torus x

theorem shift_A (i : Bool) (x : ℝ) (q : GroupQ) : A (shift i x q) = χ x * A q := by
  cases i <;> simp [shift,A_mul,torus_B,torus_A,mul_comm]

theorem shift_invariant (i : Bool) (x : ℝ) (f : GroupQ → ℂ) :
    ∫ q, f (shift i x q) ∂probability = ∫ q, f q ∂probability := by
  cases i
  · exact integral_mul_right_eq_self _ _
  exact integral_mul_left_eq_self _ _

theorem cancel (f : GroupQ → ℂ) (i : Bool) {k : ℝ} (hk : k ≠ 0)
    (h : ∀ x q, f (shift i x q) = χ (k*x) * f q) :
    ∫ q, f q ∂probability = 0 := by
  have e := shift_invariant i ((1/2)/k) f
  simp_rw [h,mul_div_cancel₀ _ hk] at e
  rw [integral_const_mul] at e
  have q := turn_ne_one (x := 1/2) (by norm_num) (by norm_num)
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,sub_eq_zero]; exact e :
    (χ (1/2)-1) * (∫ q, f q ∂probability) = 0)).resolve_left (sub_ne_zero.mpr q)

end KSVacuum.Physical.PW
