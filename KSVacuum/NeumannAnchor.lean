import KSVacuum.NeumannPrincipal
import KSVacuum.NeumannResponse

/-!
# Exponential weights about an arbitrary anchor survive all coordinate restrictions
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian Cube.Matrix
variable {B : Box I} {P : Potential I} {G : Hessian.Grid I} {α c M : ℝ}

theorem Regular.stable (h : Regular B P G α c M) (i : I) :
    Stable B P (fun j => decay α c M * G.d i j) c := by
  refine ⟨h.lower, fun x hx => ?_⟩
  have e := swap_lower ((h x hx).weighted i)
  simp only [conjugate, _root_.Matrix.of_apply, neg_mul, neg_sub_neg] at e
  exact e

theorem Stable.pinned (p : I → Prop) [DecidablePred p] {x : Pins p → ℝ} {w : I → ℝ}
    (h : Stable B P w c) (hx : x ∈ (B.part p).carrier) :
    Stable (B.rest p) (P.pinned p x) (fun j => w j.val) c := by
  constructor <;> intro y hy
  · exact principal_lower (fun i => ¬p i) (H := P.hess (join p x y)) (h.1 _ (join_mem p x y hx hy))
  · exact principal_lower (fun i => ¬p i) (H := conjugate (P.hess (join p x y)) w)
      (h.2 _ (join_mem p x y hx hy))

omit [DecidableEq I] in
theorem subset_sum (p : I → Prop) [DecidablePred p] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ j : Subtype p, f j.val) ≤ ∑ j, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)

theorem Regular.row_square (h : Regular B P G α c M) (i : I) {x : I → ℝ} (hx : x ∈ B.carrier) :
    (∑ j, exp (decay α c M * G.d i j)^2 * P.H j i x ^ 2) ≤ M^2 := by
  have e := h _ hx
  have l : decay α c M ≤ α := e.range.2.trans (half_le_self e.exponent.le)
  let f := fun j => exp (decay α c M * G.d i j) * |P.H j i x|
  have k : (∑ j, f j) ≤ M := (e.localize.lower l).1 i
  have hp (j : I) (_ : j ∈ Finset.univ) : 0 ≤ f j := mul_nonneg (exp_pos _).le (abs_nonneg _)
  have q := (sum_sq_le_sq_sum_of_nonneg hp).trans (pow_le_pow_left₀ (sum_nonneg hp) k 2)
  simpa only [f, mul_pow, sq_abs] using q

theorem Regular.restricted_row (p : I → Prop) [DecidablePred p] (h : Regular B P G α c M)
    (i : I) {x : Pins p → ℝ} (hx : x ∈ (B.part p).carrier) {y : Free p → ℝ}
    (hy : y ∈ (B.rest p).carrier) :
    (∑ j : Free p, exp (decay α c M * G.d i j.val)^2 *
      (sectionFree p x (P.H j.val i) y)^2) ≤ M^2 := by
  apply le_trans _ (h.row_square i (join_mem p x y hx hy))
  exact subset_sum (fun j => ¬p j) _ (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end KSVacuum.Neumann
