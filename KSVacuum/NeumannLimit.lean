import KSVacuum.NeumannResidual

/-!
# Eliminating the Neumann approximation errors
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann


open Filter Topology

theorem scalar_limit {c F G K L z : ℝ} (hc : 0 < c) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (h : ∀ ε ∈ Ioc (0:ℝ) 1, ∃ X : ℝ, c * X^2 ≤ X*F + K*ε ∧ z ≤ X*G + ε*L) :
    z ≤ F / c * G := by
  let b (ε : ℝ) := (F + √(c*(K*ε))) / c * G + ε*L
  have l : Continuous b := by unfold b; fun_prop
  have e : b 0 = F / c * G := by simp [b]
  rw [← e]
  refine ge_of_tendsto (l.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))] with ε hp hu
  obtain ⟨X, p, q⟩ := h ε ⟨hp, hu⟩
  apply q.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ hg
  rw [le_div_iff₀' hc, ← sub_le_iff_le_add']
  rcases le_total (c*X) F with u|u
  · exact (sub_nonpos.mpr u).trans (sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_le_mul_of_nonneg_left p hc.le, mul_nonneg hf (sub_nonneg.mpr u)]

variable {I : Type} [DecidableEq I] [Fintype I] {B : Box I} {P : Potential I}
  {w : I → ℝ} {c a : ℝ} {f g : Fn I} {df dg : I → Fn I}

namespace Test
variable (v : Test B)

theorem weighted_error (h : Curved B P w c) (d : ∀ i, Slope i f (df i)) (a : ℝ) :
    c * energy (B.W P.U) w v.g ≤
      √(energy (B.W P.U) w v.g) * √(energy (B.W P.U) w df) +
      √(B.W P.U (v.DW P w ^ 2)) * √(B.W P.U ((f-(v.D P+a • 1))^2)) := by
  have main : |B.W P.U (v.DW P w * f)| ≤
      √(energy (B.W P.U) w v.g) * √(energy (B.W P.U) w df) := by
    rw [v.parts_DW P w f df d]
    simpa only [energy, pow_two] using sum_cs (B.wsq P.U) w w v.g df
  have rem := cs (B.wsq P.U) (v.DW P w) (f-(v.D P+a • 1))
  rw [mul_sub, mul_add, mul_smul_comm, mul_one, map_sub, map_add, map_smul, v.mean_DW,
    smul_zero, add_zero] at rem
  exact (v.coercive h).trans (by linarith [(abs_le.mp main).2, (abs_le.mp rem).1])

theorem dual_error (hw : ∀ i, w i ≠ 0) (d : ∀ i, Slope i g (dg i))
    (hg : B.W P.U g = 0) (a : ℝ) (f : Fn I) :
    |B.W P.U (f * g)| ≤
      √(energy (B.W P.U) w v.g) * √(energy (B.W P.U) w⁻¹ dg) +
      √(B.W P.U ((f-(v.D P+a • 1))^2)) * √(B.W P.U (g^2)) := by
  have main : |B.W P.U (v.D P * g)| ≤
      √(energy (B.W P.U) w v.g) * √(energy (B.W P.U) w⁻¹ dg) := by
    rw [v.parts_D P g dg d]
    simpa only [energy, Pi.inv_apply, mul_inv_cancel₀ (hw _), one_mul] using
      sum_cs (B.wsq P.U) w w⁻¹ v.g dg
  have rem := cs (B.wsq P.U) (f-(v.D P+a • 1)) g
  rw [sub_mul, add_mul, smul_mul_assoc, one_mul, map_sub, map_add, map_smul, hg,
    smul_zero, add_zero] at rem
  exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp main).1, (abs_le.mp main).2,
    (abs_le.mp rem).1, (abs_le.mp rem).2]))

end Test

end KSVacuum.Neumann
