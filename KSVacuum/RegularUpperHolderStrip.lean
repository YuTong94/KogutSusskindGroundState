import KSVacuum.RegularUpperHolderCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reassigning the real parts of interpolation parameters
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Complex.HadamardThreeLines
namespace Schatten
variable {u : ℂ} {n : ℕ}

theorem strip_bound {F : ℂ → ℂ} (d : Differentiable ℂ F)
    {C : ℝ} (b : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ C)
    (l : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ 1) (r : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ 1)
    (p : 0 ≤ u.re) (q : u.re ≤ 1) : ‖F u‖ ≤ 1 := by
  have h : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨C,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact b z hz.1 hz.2
  have e := norm_le_interp_of_mem_verticalClosedStrip₀₁' F (z := u)
    ⟨p,q⟩ d.diffContOnCl h (a := 1) (b := 1) (fun z hz => l z hz) (fun z hz => r z hz)
  simpa only [Real.one_rpow,one_mul] using e

def slide (u : ℂ) (v : Fin n → ℂ) (w : ℂ) (i : Fin n) :=
  v i + (u-w) * (((v i).re/(1-u.re):ℝ) : ℂ)

theorem slide_at (v : Fin n → ℂ) : slide u v u = v := by
  funext i
  simp [slide]

theorem slide_diff (v : Fin n → ℂ) (i : Fin n) :
    Differentiable ℂ (fun w => slide u v w i) := by
  unfold slide
  exact (differentiable_const _).add
    (((differentiable_const _).sub differentiable_id).mul_const _)

theorem slide_re (h : u.re < 1) (v : Fin n → ℂ) (w : ℂ) (i : Fin n) :
    (slide u v w i).re = (v i).re * ((1-w.re)/(1-u.re)) := by
  simp only [slide,Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  have p : 0 < 1-u.re := sub_pos.mpr h
  field_simp
  ring

theorem slide_nonneg (h : u.re < 1) {v : Fin n → ℂ} (p : ∀ i, 0 ≤ (v i).re)
    {w : ℂ} (q : w.re ≤ 1) (i : Fin n) : 0 ≤ (slide u v w i).re := by
  rw [slide_re h]
  exact mul_nonneg (p i) (div_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr h.le))

theorem slide_sum (h : u.re < 1) {v : Fin n → ℂ} (s : u.re + (∑ i, (v i).re) = 1)
    {w : ℂ} (q : w.re = 0) : (∑ i, (slide u v w i).re) = 1 := by
  simp_rw [slide_re h,q,sub_zero,← sum_mul]
  rw [show (∑ i, (v i).re) = 1-u.re by linarith only [s],
    mul_div_cancel₀ _ (sub_pos.mpr h).ne']

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
