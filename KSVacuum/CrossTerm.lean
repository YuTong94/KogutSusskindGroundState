import KSVacuum.MultiplicationEnergy

/-!
# Cross term and the square completion in §7.3
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {B ζ : ℝ} {A : H →L[ℂ] H}

theorem matrix_element (h : ‖A‖ ≤ B) (v w : H) :
    |(⟪v,A w⟫_ℂ).re| ≤ B*‖v‖*‖w‖ := by
  apply (Complex.abs_re_le_norm _).trans
  exact (norm_inner_le_norm v (A w)).trans
    ((mul_le_mul_of_nonneg_left (A.le_of_opNorm_le h w) (norm_nonneg _)).trans_eq (by ring))

theorem cross_term (h : ‖A‖ ≤ B) (hζ : 0 < ζ) (v w : H)
    (hp : 0 ≤ (⟪w,A w⟫_ℂ).re) :
    (⟪v,A v⟫_ℂ).re - ζ*‖v‖^2 - B^2/ζ * ‖w‖^2 ≤
      (⟪v+w,A (v+w)⟫_ℂ).re := by
  have e : 2*B*‖v‖*‖w‖ ≤ ζ*‖v‖^2 + B^2/ζ * ‖w‖^2 := by
    rw [div_mul_eq_mul_div]
    field_simp
    linarith [sq_nonneg (ζ*‖v‖-B*‖w‖)]
  simp only [map_add,inner_add_left,inner_add_right,Complex.add_re]
  linarith only [e,hp,(abs_le.mp (matrix_element h v w)).1,
    (abs_le.mp (matrix_element h w v)).1]

namespace Physical
variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x u x₀ J : ℝ}

theorem lower_block (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : 1 < m) (hζ : 0 < ζ) (v w : States hn j)
    (h : casimir v + J^2*‖w‖^2 ≤ casimir (v+w)) :
    form hn hm j x u v - ζ*‖v‖^2 + (x₀*J^2/2 - budget N x₀ ^ 2/ζ)*‖w‖^2 ≤
      form hn hm j x u (v+w) := by
  have hx' := hx₀.trans_le hx
  have hb : ‖multiplier hn hm x u‖ ≤ budget N x₀ :=
    (multiplier_norm hn hm hx' hu hu').trans (div_le_div_of_nonneg_left (by positivity) hx₀ hx)
  have hm' := cross_term hb hζ v.val w.val (multiplier_positive hn hm hx' hu w.val)
  rw [form_eq,form_eq,Submodule.coe_add]
  change (⟪v.val,multiplier hn hm x u v.val⟫_ℂ).re - ζ*‖v‖^2 -
    budget N x₀ ^ 2/ζ*‖w‖^2 ≤ _ at hm'
  linarith only [hm',mul_le_mul_of_nonneg_left h hx'.le,
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ J^2*‖w‖^2)]

end Physical
end KSVacuum
