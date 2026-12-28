import Mathlib.Analysis.Normed.Operator.Basic
import KSVacuum.Balanced
import KSVacuum.HeatTrace

/-!
# Spectral transfer in §4.2

The lower comparison of positive matrix elements and the upper bound
from the row norms imply an explicit uniform gap. Neither eigenvector
is required to have a fixed sign.
-/

noncomputable section
open Real
namespace KSVacuum.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  {K : E →L[ℝ] E} {H : E} {c z : ℝ}

/-- H is the L² row norm of the restricted kernel. -/
structure Comparison (K : E →L[ℝ] E) (H : E) (c : ℝ) : Prop where
  c_pos : 0 < c
  contraction : ‖K‖ ≤ 1
  positive : ∀ f, 0 ≤ f → 0 ≤ inner ℝ f H
  minor : ∀ f g, 0 ≤ f → 0 ≤ g → c * inner ℝ f H * inner ℝ g H ≤ inner ℝ f (K g)
  major : ∀ f, 0 ≤ f →
    inner ℝ f (K f) ≤ ‖f‖ * (inner ℝ f H + ‖f‖ / 1000)

def separation (c : ℝ) := min (1/100) (36/25 * c)

theorem separation_pos (h : 0 < c) : 0 < separation c := lt_min (by norm_num) (by positivity)

namespace Comparison
variable (h : Comparison K H c)
include h

omit [HasSolidNorm E] [IsOrderedAddMonoid E] in
theorem pairing_le (f : E) : inner ℝ f (K f) ≤ ‖f‖^2 := by
  have k := K.le_of_opNorm_le h.contraction f
  rw [one_mul] at k
  rw [sq]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm f _).trans
    (mul_le_mul_of_nonneg_left k (norm_nonneg _)))

omit [HasSolidNorm E] [IsOrderedAddMonoid E] in
theorem cross_nonneg {f g : E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ inner ℝ f (K g) :=
  (mul_nonneg (mul_nonneg h.c_pos.le (h.positive f hf)) (h.positive g hg)).trans
    (h.minor f g hf hg)

omit [HasSolidNorm E] [IsOrderedAddMonoid E] in
theorem overlap {f : E} (hf : 0 ≤ f) (hn : ‖f‖^2 = 1/2)
    (hp : 49/100 ≤ inner ℝ f (K f)) :
    3/5 ≤ inner ℝ f H := by
  have e := h.major f hf
  have b : ‖f‖ ≤ 4/5 := by nlinarith [norm_nonneg f]
  have hm := mul_le_mul_of_nonneg_right b (add_nonneg (h.positive f hf)
    (div_nonneg (norm_nonneg f) (by norm_num : (0:ℝ) ≤ 1000)))
  linarith

theorem separated {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (he : K u = u) (hf : K v = z • v) (hz : z ≤ 1) :
    z ≤ 1 - separation c := by
  rcases le_or_gt z (99/100) with hlow | hhigh
  · linarith [show separation c ≤ 1/100 from min_le_left _ _]
  obtain ⟨f,h1,hp,hn,hz'⟩ := balanced_test hu hv ho he hf hz
  have e : z ≤ inner ℝ f⁺ (K f⁺) - inner ℝ f⁻ (K f⁺) -
      (inner ℝ f⁺ (K f⁻) - inner ℝ f⁻ (K f⁻)) := by
    simpa only [map_sub, inner_sub_left, inner_sub_right] using
      (show z ≤ inner ℝ (f⁺ - f⁻) (K (f⁺ - f⁻)) by rwa [posPart_sub_negPart])
  have k : inner ℝ f⁺ (K f⁺) + inner ℝ f⁻ (K f⁺) +
      (inner ℝ f⁺ (K f⁻) + inner ℝ f⁻ (K f⁻)) ≤ 1 := by
    have w : ‖f⁺ + f⁻‖ = 1 := by rw [posPart_add_negPart, norm_abs_eq_norm, h1]
    have a := h.pairing_le (f⁺ + f⁻)
    rw [w, one_pow] at a
    simpa only [map_add, inner_add_left, inner_add_right] using a
  have a := posPart_nonneg f
  have b := negPart_nonneg f
  have s₁ := h.cross_nonneg a b
  have s₂ := h.cross_nonneg b a
  have f₁ := h.overlap a hp (by linarith [h.pairing_le f⁻])
  have f₂ := h.overlap b hn (by linarith [h.pairing_le f⁺])
  have q (g j : E) (hg : 0 ≤ g) (hj : 0 ≤ j)
      (eg : 3/5 ≤ inner ℝ g H) (ej : 3/5 ≤ inner ℝ j H) :
      c * (3/5) * (3/5) ≤ inner ℝ g (K j) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left eg h.c_pos.le) ej
      (by norm_num) (mul_nonneg h.c_pos.le (h.positive g hg))).trans (h.minor g j hg hj)
  linarith [q _ _ a b f₁ f₂, q _ _ b a f₂ f₁, show separation c ≤ 36/25*c from min_le_right _ _]

/-- Convert from the transfer time for H' back to the box-unit spectrum. -/
theorem compact_gap (S : HeatSpectrum) {x₀ x t : ℝ} (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) (ht : 0 < t) (ht' : t ≤ 2) {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (he : K u = u) (hf : K v = exp (-t * (S.gap / x)) • v) :
    x₀ * separation c / 2 ≤ S.gap := by
  have hx' := hx₀.trans_le hx
  have eg := S.gap_nonneg
  have hz : exp (-t * (S.gap / x)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have e := h.separated hu hv ho he hf hz
  have k : separation c ≤ t * (S.gap/x) := by linarith [add_one_le_exp (-t * (S.gap/x))]
  rw [← mul_div_assoc, le_div_iff₀ hx'] at k
  linarith [mul_le_mul_of_nonneg_left hx (separation_pos h.c_pos).le,
    mul_le_mul_of_nonneg_right ht' eg]

end Comparison
end KSVacuum.Transfer
