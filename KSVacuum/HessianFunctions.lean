import KSVacuum.HessianRoot

/-!
# Exponential locality in the quadratic coordinate map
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
open scoped MatrixOrder

def rootCost (V α c M : ℝ) (k : ℕ) := 2/π * (bill V α c M k + bill V α c M k)

theorem first_path : Path (fun _ => 1) (fun t => t^2) :=
  ⟨continuous_const,by fun_prop,fun t _ =>
    ⟨zero_le_one,sq_nonneg t,le_add_of_nonneg_right (sq_nonneg _)⟩⟩

theorem second_path : Path (fun t => t^2) (fun _ => 1) :=
  ⟨by fun_prop,continuous_const,fun t _ =>
    ⟨sq_nonneg t,zero_le_one,le_add_of_nonneg_left (sq_nonneg _)⟩⟩

namespace Localized
variable (h : Localized G α c M H)
include h

omit [DecidableEq I] in
theorem rootCost_nonneg (hv : 0 ≤ V) (k : ℕ) : 0 ≤ rootCost V α c M k :=
  mul_nonneg (by positivity) (add_nonneg (h.bill_nonneg hv k) (h.bill_nonneg hv k))

theorem inverse_sqrt (s : H.IsHermitian) (v : G.Growth V k) (hv : 0 ≤ V) :
    G.Bound (decay α c M/2) (rootCost V α c M k) (CFC.sqrt H)⁻¹ := by
  have p := posdef h.positive h.gap s
  rw [root_expansion p]
  exact ((first_path.bound p h v hv).add (second_path.bound p h v hv)).smul
    (show 0 ≤ 2/π by positivity)

theorem sqrt (s : H.IsHermitian) (v : G.Growth V k) (hv : 0 ≤ V) :
    G.Bound (decay α c M/2) (M * rootCost V α c M k) (CFC.sqrt H) := by
  have p := posdef h.positive h.gap s
  rw [root_product p]
  have l := h.localize.lower (η:=decay α c M/2) (by linarith [h.range.2,h.exponent])
  exact l.mul (h.inverse_sqrt s v hv) (half_pos h.range.1).le h.size (h.rootCost_nonneg hv k)

end Localized
end KSVacuum.Hessian
