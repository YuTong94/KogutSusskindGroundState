import KSVacuum.RectGaugeTurn

/-!
# Orthogonal colour changes and the supremum norm of a triple
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas ExponentialDensity Finset
variable (h : GroupQ) (x y : Color) (i : Fin 3)

theorem turn_inverse : turn h⁻¹ (turn h x) = x := by
  apply embed_injective
  rw [turn_embed,turn_embed,adj,adj]
  have t : (h⁻¹ : GroupQ).val = (h.val)⁻¹ := by
    apply mul_left_cancel₀ (unit_ne h)
    rw [mul_inv_cancel₀ (unit_ne h)]
    exact congrArg reprQ (mul_inv_cancel h)
  rw [t,inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (unit_ne _),one_mul,
    mul_assoc,inv_mul_cancel₀ (unit_ne _),mul_one]

theorem turn_norm : ‖turn h x‖ ≤ 2 * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have d : (turn h x j)^2 ≤ ∑ i, (turn h x i)^2 :=
    single_le_sum (f := fun i => (turn h x i)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [turn_mass] at d
  have a : ∑ i, x i ^ 2 ≤ ∑ _ : Fin 3, ‖x‖^2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at a
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (turn h x j),norm_nonneg x,sq_nonneg ‖x‖]

theorem turn_dot : ∑ i, turn h x i * turn h y i = ∑ i, x i * y i := by
  have q := turn_mass h (x+y)
  have d := turn_mass h x
  have e := turn_mass h y
  rw [map_add] at q
  simp only [Fin.sum_univ_three,Pi.add_apply] at *
  linarith

theorem turn_chi {N M T : ℕ} (U : Edge N M T → GroupQ) (v : Vert N M T)
    (z : Fin 3 → ℤ) (i : Fin 3) (H : Vert N M T → GroupQ) :
    TreeChart.chi v z i (changeFrame U H) = turn (H v)⁻¹ (TreeChart.chi v z i U) := by
  apply embed_injective
  rw [TreeChart.chi_frame,turn_embed]

end KSVacuum.Haar.Forest.Rect.Mesh
