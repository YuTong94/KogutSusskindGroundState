import KSVacuum.GramControl

/-!
# Boundedness of the product pairing in the graph norms
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

theorem norm_part (x y : Fields N) :
    ‖⟪x,mainGram k c N y⟫_ℂ‖ ≤ W k 0 c 1 x * W k 0 c 1 y := by
  rw [main_pair]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) (norm_inner_le_norm _ _)).trans ?_)
  unfold W
  rw [add_mul,add_mul]
  gcongr <;> linarith only [norm_nonneg y,norm_nonneg (A k 0 c 1 N y),
    norm_nonneg (adjoint (G k 0 N) y)]

theorem bound_parts (v : System N m) :
    ‖v.1‖ ≤ size k D c t v ∧ ‖v.2.1‖ ≤ size k D c t v ∧ ‖v.2.2‖ ≤ size k D c t v ∧
    ‖A k D c t N v.1‖ ≤ size k D c t v ∧ ‖adjoint (G k D N) v.1‖ ≤ size k D c t v := by
  unfold size W
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [norm_nonneg v.1,norm_nonneg v.2.1,norm_nonneg v.2.2,
    norm_nonneg (A k D c t N v.1),norm_nonneg (adjoint (G k D N) v.1)]

include h p' in
theorem penalty_part (v : System N m) : ‖residual g f D v.1 v.2.2‖ ≤ 3*size k D c t v := by
  rw [residual]
  apply (norm_sub_le _ _).trans
  unfold size W
  linarith only [M_adjoint h p' v.2.2,norm_nonneg v.1,norm_nonneg v.2.1,
    norm_nonneg (A k D c t N v.1),norm_nonneg (adjoint (G k D N) v.1)]

include h p' in
theorem saddle_upper (v w : System N m) :
    ‖bracket v (saddle g f D c t N m w)‖ ≤ 16*size k D c t v * size k D c t w := by
  rw [saddle_pair]
  obtain ⟨r₁,r₂,_,r₃,_⟩ := bound_parts (k := k) (D := D) (c := c) (t := t) v
  obtain ⟨s₁,s₂,_,s₃,_⟩ := bound_parts (k := k) (D := D) (c := c) (t := t) w
  have pv := penalty_part (D := D) (c := c) (t := t) h p' v
  have pw := penalty_part (D := D) (c := c) (t := t) h p' w
  have lv := (L_norm h p' v.1).trans (mul_le_mul_of_nonneg_left r₁ (by norm_num : (0:ℝ) ≤ 3))
  have lw := (L_norm h p' w.1).trans (mul_le_mul_of_nonneg_left s₁ (by norm_num : (0:ℝ) ≤ 3))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _))) (norm_inner_le_norm _ _))) (norm_inner_le_norm _ _)).trans ?_)
  have e := size_nonneg (k := k) (D := D) (c := c) (t := t) v
  linarith only [mul_le_mul r₃ s₃ (norm_nonneg _) e,
    mul_le_mul pv pw (norm_nonneg _) (by positivity),
    mul_le_mul lv s₂ (norm_nonneg _) (by positivity),mul_le_mul r₂ lw (norm_nonneg _) e]

end KSVacuum.Uneven.Slab
