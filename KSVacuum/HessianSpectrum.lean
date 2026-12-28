import KSVacuum.HessianResolvent
import KSVacuum.RootIntegral

/-!
# Algebra and entries in the eigenbasis of a symmetric Hessian
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}

theorem diagonal_eval (s : H.IsHermitian) (f : ℝ → ℝ) :
    s.cfc f = conjStarAlgAut ℝ (Mat I) s.eigenvectorUnitary
      (diagonal (fun i => f (s.eigenvalues i))) := rfl

theorem entry_eval (s : H.IsHermitian) (f : ℝ → ℝ) (i j : I) :
    s.cfc f i j = ∑ k, s.eigenvectorUnitary.val i k * f (s.eigenvalues k) *
      (star s.eigenvectorUnitary.val) k j := by
  rw [diagonal_eval,conjStarAlgAut_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem mul_eval (s : H.IsHermitian) (f g : ℝ → ℝ) :
    s.cfc f * s.cfc g = s.cfc (fun x => f x * g x) := by
  rw [diagonal_eval,diagonal_eval,diagonal_eval,← map_mul,diagonal_mul_diagonal]

theorem sub_eval (s : H.IsHermitian) (f g : ℝ → ℝ) :
    s.cfc f - s.cfc g = s.cfc (fun x => f x - g x) := by
  rw [diagonal_eval,diagonal_eval,diagonal_eval,← map_sub,diagonal_sub]

theorem one_eval (s : H.IsHermitian) :
    s.cfc (fun _ => 1) = 1 := by rw [diagonal_eval,diagonal_one,map_one]

theorem id_eval (s : H.IsHermitian) :
    s.cfc id = H := s.spectral_theorem.symm

theorem pencil_eval (s : H.IsHermitian) (a b : ℝ) :
    pencil H a b = s.cfc (fun x => a*x+b) := by
  rw [pencil]
  conv_lhs => rw [← id_eval s,← one_eval s]
  rw [diagonal_eval,diagonal_eval,diagonal_eval,← map_smul,← map_smul,← map_add,
    ← diagonal_smul,← diagonal_smul,diagonal_add]
  simp

theorem agree (s : H.IsHermitian) (e : ∀ i, f (s.eigenvalues i) = g (s.eigenvalues i)) :
    s.cfc f = s.cfc g := by
  rw [diagonal_eval,diagonal_eval]
  simp only [e]

theorem inverse_eval (h : H.PosDef) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 1 ≤ a+b) :
    (pencil H a b)⁻¹ = h.isHermitian.cfc (fun x => (a*x+b)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [pencil_eval h.isHermitian,mul_eval]
  apply Eq.trans _ (one_eval h.isHermitian)
  apply agree
  intro i
  have hp := h.eigenvalues_pos i
  exact mul_inv_cancel₀ ((margin_pos hp).trans_le (denominator hp ha hb hu)).ne'

end KSVacuum.Hessian
