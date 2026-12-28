import KSVacuum.SlabFrequencyChange

/-!
# A common norm at all real frequencies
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

include a a'

theorem form_shift (i j : ZMod N) (z : Triple) :
    form c t (symbol k D i j) z ≤
      2 * form c t' (symbol k D' i j) z + 36*B*square z := by
  let q := symbol k D i j
  let r := symbol k D' i j
  have v : electric q z ≤ 2*electric r z + 32*square z := by
    change ‖D*z 0-q 0*z 2‖^2 + ‖D*z 1-q 1*z 2‖^2 ≤
      2*(‖D'*z 0-q 0*z 2‖^2 + ‖D'*z 1-q 1*z 2‖^2) + 32*square z
    unfold square
    linarith only [channel_shift D D' a.phase a'.phase (z 0) (q 0*z 2),
      channel_shift D D' a.phase a'.phase (z 1) (q 1*z 2),sq_nonneg ‖z 2‖]
  have l := stiffness_pos a.length (show 0 ≤ momentum q by unfold momentum; positivity) a'.cosine
  change c⁻¹*electric q z + stiffness c (momentum q) t*magnetic q z ≤
    2*(c⁻¹*electric r z + stiffness c (momentum q) t'*magnetic q z) + 36*B*square z
  linarith only [magnetic_shift a a' q z,
    mul_le_mul_of_nonneg_left v (inv_nonneg.mpr a.length.le),
    mul_nonneg l.le (show 0 ≤ magnetic q z from sq_nonneg _),
    mul_le_mul_of_nonneg_right ((inv_le_scale a.length).trans a.aspect) (square_pos z)]

theorem A_shift (Y : Fields N) :
    ‖A k D c t N Y‖^2 ≤ 2 * ‖A k D' c t' N Y‖^2 + 36*B*‖Y‖^2 := by
  have e := sum_le_sum (s := univ) fun (i : ZMod N) _ => sum_le_sum (s := univ) fun j _ =>
    form_shift (k := k) a a' i j (modes N (field N Y) i j)
  simp only [sum_add_distrib,← mul_sum,factor_sum a.length a.cosine,
    factor_sum a.length a'.cosine,modes_size] at e
  rw [field_norm,A_apply,field_norm,A_apply,field_norm]
  have hn := NeZero.pos N
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  linarith only [e]

theorem grad_shift (v : Nodes N) :
    ‖G k D N v - G k D' N v‖ ≤ 4 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [field_norm,map_sub,G_apply,G_apply,mul_pow,node_norm]
  have q : ‖D-D'‖^2 ≤ 4^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith only [a.phase,a'.phase])
  have s : volume (gradient k D (node N v) - gradient k D' (node N v)) =
      weight ((D-D') • node N v) := by
    rw [volume,Fin.sum_univ_three,sub_smul]
    have z : weight (0 : CPlane N) = 0 := by simp [weight]
    simp [gradient,z]
  rw [s,weight_smul]
  exact mul_le_mul_of_nonneg_right q (weight_nonneg _)

end KSVacuum.Uneven.Slab
