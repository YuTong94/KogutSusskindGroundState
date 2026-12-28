import KSVacuum.PencilInverse

/-!
# The resolvent estimate uniform on the positive half-line
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]

def margin (c : ℝ) := min c 1

theorem margin_pos (hc : 0 < c) : 0 < margin c := lt_min hc one_pos

theorem denominator (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 1 ≤ a+b) :
    margin c ≤ a*c+b := by
  apply (le_mul_of_one_le_left (margin_pos hc).le hl).trans
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
    (mul_le_of_le_one_right hb (min_le_right _ _))

namespace Localized
variable (h : Localized G α c M H)
include h

theorem uniform_entry (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 1 ≤ a+b) (i j : I) :
    |(pencil H a b)⁻¹ i j| ≤ 2 / margin c * exp (-decay α c M*G.d i j) := by
  have p := margin_pos h.gap
  have w := denominator h.gap ha hb hl
  exact (h.entry ha hb (p.trans_le w) i j).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) p w) (exp_pos _).le)

theorem resolvent (g : G.Growth V k) (hv : 0 ≤ V) (t : ℝ) (ht : 0 ≤ t) :
    G.Bound (decay α c M/2) (2/(c+t) * price V (decay α c M) k)
      (H + t • (1 : Mat I))⁻¹ := by
  have e : 0 < c+t := by linarith [h.gap]
  apply g.bound hv h.range.1 (by positivity)
  intro i j
  simpa [pencil] using h.entry zero_le_one ht (by simpa using e) i j

theorem stationary (g : G.Growth V k) (hv : 0 ≤ V) :
    G.Bound (decay α c M/2) (2/c * price V (decay α c M) k) H⁻¹ := by
  simpa using h.resolvent g hv 0 le_rfl

end Localized
end KSVacuum.Hessian
