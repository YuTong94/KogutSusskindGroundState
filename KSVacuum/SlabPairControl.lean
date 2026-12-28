import KSVacuum.SlabAligned

/-!
# Combining a relative form error with two errors at its inputs
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem composite_error {J : E →ₗ[ℂ] E} {u : Weight E}
    {δ A B : ℝ} {x y x' y' : E} (hδ : 0 ≤ δ) (hu : δ ≤ 1)
    (h : ∀ v w, ‖⟪J (u.up v),J (u.down w)⟫_ℂ - ⟪J v,J w⟫_ℂ‖ ≤ δ*‖J v‖*‖J w‖)
    (hx : ‖J x‖ ≤ A) (hy : ‖J y‖ ≤ B)
    (ex : ‖J x' - J x‖ ≤ δ*A) (ey : ‖J y' - J y‖ ≤ δ*B) :
    ‖⟪J (u.up x'),J (u.down y')⟫_ℂ - ⟪J x,J y⟫_ℂ‖ ≤ 7*δ*A*B := by
  have a := (norm_nonneg _).trans hx
  have b := (norm_nonneg _).trans hy
  have xh : ‖J x'‖ ≤ 2*A :=
    (norm_le_norm_sub_add _ (J x)).trans (by
      linarith only [ex,hx,mul_le_mul_of_nonneg_right hu a])
  have yh : ‖J y'‖ ≤ 2*B :=
    (norm_le_norm_sub_add _ (J y)).trans (by
      linarith only [ey,hy,mul_le_mul_of_nonneg_right hu b])
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪J x', J y'⟫_ℂ _).trans
  apply (add_le_add (h _ _) (paired_changes hδ hu hx hy ex ey)).trans
  have k := mul_le_mul (mul_le_mul_of_nonneg_left xh hδ) yh (norm_nonneg _) (by positivity)
  linarith only [k]

structure Tolerance (c ε δ : ℝ) : Prop where
  nonneg : 0 ≤ ε
  id : ε ≤ δ
  elec : √c⁻¹*ε ≤ δ
  mag : √c*(2*ε) ≤ δ
  shift : 6*(ε*(c/π)) ≤ δ
  unit : δ ≤ 1

def ratio (c : ℝ) := 1 + √c⁻¹ + 2*√c + 6*(c/π)

variable {c ε δ : ℝ}

theorem ratio_ge (hc : 0 < c) : 1 ≤ ratio c := by
  unfold ratio
  have := pi_pos
  linarith [sqrt_nonneg c,sqrt_nonneg c⁻¹,show 0 ≤ c/π by positivity]

theorem tolerance (hc : 0 < c) (he : 0 ≤ ε) (hr : ratio c * ε ≤ δ) (hd : δ ≤ 1) :
    Tolerance c ε δ := by
  have e : ε ≤ ratio c * ε := le_mul_of_one_le_left he (ratio_ge hc)
  have a : 0 ≤ √c⁻¹*ε := by positivity
  have b : 0 ≤ √c*ε := by positivity
  have g : 0 ≤ c/π*ε := by positivity
  unfold ratio at hr
  exact ⟨he,e.trans (by exact hr),by linarith,by linarith,by linarith,hd⟩

end KSVacuum.Uneven.Slab
