import KSVacuum.SlabMaps

/-!
# Bounds on the Euclidean versions of the scaled operators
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

theorem weight_smul (b : ℂ) (u : CPlane N) : weight (b • u) = ‖b‖^2 * weight u := by
  simp only [weight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← mul_sum]

theorem volume_smul (b : ℂ) (u : Channels N) : volume (b • u) = ‖b‖^2 * volume u := by
  simp only [volume,Pi.smul_apply,weight_smul,← mul_sum]

theorem variation_smul (k : ℕ) (b : ℂ) (u : Channels N) :
    variation k (b • u) = ‖b‖^2 * variation k u := by
  have x (v : CPlane N) : cdx k (b • v) = b • cdx k v := by
    funext i j
    simp only [cdx,Pi.smul_apply,smul_eq_mul]
    ring
  have y (v : CPlane N) : cdy k (b • v) = b • cdy k v := by
    funext i j
    simp only [cdy,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [variation,Pi.smul_apply,x,y,weight_smul,mul_sum,mul_add]

include h p'

theorem M_bound (v : Nodes N) : ‖M g f N m v‖^2 ≤ 9 * ‖v‖^2 := by
  rw [node_norm,M_apply,weight_smul,Complex.norm_natCast,node_norm]
  have z := g.large
  refine le_trans (mul_le_mul_of_nonneg_left
    (upper_complex h p' false false (node N v)) (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp)

theorem L_bound (v : Fields N) : ‖L g f N m v‖^2 ≤ 9 * ‖v‖^2 := by
  rw [field_norm,L_apply,volume_smul,Complex.norm_natCast,field_norm]
  have z := g.large
  refine le_trans (mul_le_mul_of_nonneg_left (upper_channels h p' (field N v)) (sq_nonneg _)) ?_
  unfold volume
  exact le_of_eq (by field_simp)

theorem R_bound (v : Fields m) :
    ‖R g f m N v‖^2 + variation k (field N (R g f m N v)) ≤ liftCost * ‖v‖^2 := by
  rw [field_norm,R_apply,volume_smul,variation_smul,← mul_add,norm_inv,Complex.norm_natCast,
    ← scaled_lift_norm,field_norm]
  exact scaled_bound h.toRepeats p'.toRepeats _

theorem R₀_bound (v : Nodes m) :
    ‖R₀ g f m N v‖^2 +
    weight (cdx k (node N (R₀ g f m N v))) + weight (cdy k (node N (R₀ g f m N v))) ≤
      liftCost * ‖v‖^2 := by
  have x (b : ℂ) (v : CPlane N) : cdx k (b • v) = b • cdx k v := by
    funext i j
    simp only [cdx,Pi.smul_apply,smul_eq_mul]
    ring
  have y (b : ℂ) (v : CPlane N) : cdy k (b • v) = b • cdy k v := by
    funext i j
    simp only [cdy,Pi.smul_apply,smul_eq_mul]
    ring
  rw [node_norm,node_norm,R₀_apply,x,y,weight_smul,weight_smul,weight_smul,← mul_add,← mul_add,
    norm_inv,Complex.norm_natCast]
  exact complex_bound h.toRepeats p'.toRepeats false false _

end KSVacuum.Uneven.Slab
