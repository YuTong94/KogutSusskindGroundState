import KSVacuum.SlabPairControl

/-!
# Estimates of the magnetic and electric forms in the unshifted graph norm
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N m : ℕ} [NeZero N]
variable {c t : ℝ}
variable {u : Weight (Nodes N)} {v : Weight (Fields N)} {ε δ : ℝ}
variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

theorem W_lo (x : Fields N) :
    ‖x‖ ≤ W k D c t x ∧ ‖A k D c t N x‖ ≤ W k D c t x ∧
      ‖adjoint (G k D N) x‖ ≤ W k D c t x := by
  unfold W
  refine ⟨?_,?_,?_⟩ <;> linarith [norm_nonneg x,norm_nonneg (A k D c t N x),
    norm_nonneg (adjoint (G k D N) x)]

theorem magnetic_le (x : Fields N) :
    ‖magRoot k N c t (magneticCurl k N x)‖ ≤ W k D c t x := by
  change ‖magneticRoot k N c t x‖ ≤ _
  rw [← magnetic_component k D]
  exact (component_norm _ _).trans (W_lo _).2.1

theorem electric_le {i : Fin 3} (hi : i ≠ 2) (x : Fields N) :
    ‖electricRoot k D c i N x‖ ≤ W k D c t x := by
  rw [← electric_component k D c t i hi]
  exact (component_norm _ _).trans (W_lo _).2.1

variable (l : Aligned u v) (h : Both u v (G k 0 N) ε) (e : Tolerance c ε δ)
include l h e

theorem electric_form {i : Fin 3} (hi : i ≠ 2) (x y : Fields N) :
    let J := electricRoot k D c i N
    ‖⟪J (v.up x),J (v.down y)⟫_ℂ - ⟪J x,J y⟫_ℂ‖ ≤
      3*δ * W k D c t x * W k D c t y := by
  dsimp only
  rw [inner_conjugated (v := u)]
  apply paired_changes (e.nonneg.trans e.id) e.unit (electric_le hi x) (electric_le hi y)
  · exact (electric_change l.flip h.2 e.nonneg D i x).trans
      (mul_le_mul e.elec (W_lo _).1 (norm_nonneg _) (e.nonneg.trans e.id))
  · exact (electric_change l h.1 e.nonneg D i y).trans
      (mul_le_mul e.elec (W_lo _).1 (norm_nonneg _) (e.nonneg.trans e.id))

include a in
theorem mag_delta (x : Fields N) :
    ‖magRoot k N c t (conjugated v u (magneticCurl k N) x) -
      magRoot k N c t (magneticCurl k N x)‖ ≤ δ * W k D c t x := by
  rw [← map_sub]
  apply (root_bound a.length a.cosine _).trans
  apply (mul_le_mul_of_nonneg_left (curl_change l h.1 e.nonneg x) (sqrt_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul e.mag (W_lo _).1 (norm_nonneg _) (e.nonneg.trans e.id)

include a in
theorem magnetic_form (x y : Fields N) :
    let J := magneticRoot k N c t
    ‖⟪J (v.up x),J (v.down y)⟫_ℂ - ⟪J x,J y⟫_ℂ‖ ≤
      7*δ * W k D c t x * W k D c t y := by
  have p := composite_error (u := u) (e.nonneg.trans e.id) e.unit
    (fun z w => (magnetic_change a.length a.cosine h e.nonneg (e.shift.trans e.unit) z w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e.shift (norm_nonneg _))
        (norm_nonneg _)))
    (magnetic_le x) (magnetic_le y) (mag_delta a l.flip h.flip e x) (mag_delta a l h e y)
  rw [show u.up (conjugated v.flip u.flip (magneticCurl k N) x) =
    magneticCurl k N (v.up x) from u.up_down _,
    show u.down (conjugated v u (magneticCurl k N) y) =
    magneticCurl k N (v.down y) from u.down_up _] at p
  exact p

include a in
theorem energy_change (x y : Fields N) :
    ‖⟪A k D c t N (v.up x), A k D c t N (v.down y)⟫_ℂ -
      ⟪A k D c t N x,A k D c t N y⟫_ℂ‖ ≤
      13*δ * W k D c t x * W k D c t y := by
  have b := electric_form (D := D) (t := t) l h e (i := 0) (by decide) x y
  have d := electric_form (D := D) (t := t) l h e (i := 1) (by decide) x y
  have m := magnetic_form a l h e x y
  rw [pair_split,pair_split,add_sub_add_comm,add_sub_add_comm]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add b d)) m).trans_eq
  ring

end KSVacuum.Uneven.Slab
