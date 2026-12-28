import KSVacuum.NeumannLimit

/-!
# Brascamp–Lieb covariance estimate on a finite box

The unweighted positive lower bound controls the approximation process.
Only the conjugated lower bound appears in the final constant.
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

variable {B : Box I} {P : Potential I} {w : I → ℝ} {c b : ℝ}
  {f g : Fn I} {df dg : I → Fn I}

theorem centered (hc : 0 < c) (h : Curved B P 1 c)
    (hb : 0 < b) (k : Curved B P w b) (hw : ∀ i, w i ≠ 0)
    (d : ∀ i, Slope i f (df i)) (e : ∀ i, Slope i g (dg i)) (hg : B.W P.U g = 0) :
    |B.W P.U (f * g)| ≤
      √(energy (B.W P.U) w df) / b * √(energy (B.W P.U) w⁻¹ dg) := by
  obtain ⟨K, _, hk⟩ := residual_bound w hc h f
  refine scalar_limit (K := K) (L := √(B.W P.U (g^2))) hb (sqrt_nonneg _) (sqrt_nonneg _) ?_
  intro ε hε
  obtain ⟨v, a, r⟩ := weighted_range hc.le h f (sq_pos_of_pos hε.1)
  have le := r.le.trans (pow_le_one₀ hε.1.le hε.2)
  have re := (sqrt_le_sqrt r.le).trans_eq (Real.sqrt_sq hε.1.le)
  refine ⟨√(energy (B.W P.U) w v.g), ?_, ?_⟩
  · rw [Real.sq_sqrt (energy_nonneg ..)]
    exact (v.weighted_error k d a).trans
      (add_le_add le_rfl (mul_le_mul (hk v a le) re (sqrt_nonneg _) ((sqrt_nonneg _).trans (hk v a le))))
  · exact (v.dual_error hw e hg a f).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right re (sqrt_nonneg _)))

namespace Box
omit [DecidableEq I]

def avg (B : Box I) (U : Fn I) : Fn I →ₗ[ℝ] ℝ := (B.W U 1)⁻¹ • B.W U

variable (B : Box I) (U : Fn I)

theorem avg_apply (f : Fn I) : B.avg U f = B.W U f / B.W U 1 := by
  simp [avg, div_eq_inv_mul]

theorem avg_one : B.avg U 1 = 1 := by
  rw [avg_apply, div_self (B.partition_pos _).ne']

theorem center_zero (g : Fn I) : B.W U (g - B.avg U g • 1) = 0 := by
  rw [map_sub, map_smul, smul_eq_mul, avg_apply, div_mul_cancel₀ _ (B.partition_pos U).ne', sub_self]

theorem avg_energy (w : I → ℝ) (df : I → Fn I) :
    energy (B.avg U) w df = energy (B.W U) w df / B.W U 1 := by
  simp only [energy, avg_apply, Finset.sum_div, mul_div_assoc]

end Box

theorem slope_center (B : Box I) (U : Fn I) (e : ∀ i, Slope i g (dg i)) :
    ∀ i, Slope i (g - B.avg U g • 1) (dg i) := by
  intro i
  simpa using (e i).sub ((Slope.one i).smul (B.avg U g))

theorem covariance (hc : 0 < c) (h : Curved B P 1 c)
    (hb : 0 < b) (k : Curved B P w b) (hw : ∀ i, w i ≠ 0)
    (d : ∀ i, Slope i f (df i)) (e : ∀ i, Slope i g (dg i)) :
    |B.avg P.U (f * g) - B.avg P.U f * B.avg P.U g| ≤
      √(energy (B.avg P.U) w df) / b * √(energy (B.avg P.U) w⁻¹ dg) := by
  have z := B.partition_pos P.U
  have m := centered hc h hb k hw d (slope_center B P.U e) (B.center_zero _ g)
  have r : B.avg P.U (f * g) - B.avg P.U f * B.avg P.U g =
      B.avg P.U (f * (g - B.avg P.U g • 1)) := by
    rw [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul, mul_comm (B.avg P.U g)]
  rw [r, B.avg_apply, abs_div, abs_of_pos z, B.avg_energy, B.avg_energy,
    Real.sqrt_div (energy_nonneg ..), Real.sqrt_div (energy_nonneg ..)]
  apply (div_le_div_of_nonneg_right m z.le).trans_eq
  have q := Real.sqrt_pos.mpr z
  field_simp
  rw [Real.sq_sqrt z.le]

end KSVacuum.Neumann
