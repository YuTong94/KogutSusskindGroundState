import KSVacuum.EllipticTraceSupport

/-!
# The unit-interval trace identity and its quadratic integral estimate
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {P Q U V : Slice N} {a : Fin 3}
open MeasureTheory Hessian
variable {g f : AxisMap k} {D : Readback k N m}
variable {j l : Site m} {Z : Finset (Site N)}

theorem unit_norm_sq {F : ℝ → ℂ} (hf : Continuous F) :
    ‖∫ t in (0:ℝ)..1, F t‖^2 ≤ ∫ t in (0:ℝ)..1, ‖F t‖^2 := by
  let X := ‖∫ t in (0:ℝ)..1, F t‖
  have b : X ≤ ∫ t in (0:ℝ)..1, ‖F t‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have p : 0 ≤ X := norm_nonneg _
  have u := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_const.mul hf.norm).intervalIntegrable _ _)
    ((continuous_const.add (hf.norm.pow 2)).intervalIntegrable _ _)
    (fun t _ => show (2*X)*‖F t‖ ≤ X^2+‖F t‖^2 by nlinarith [sq_nonneg (X-‖F t‖)])
  simp only [Pi.mul_apply,Pi.add_apply] at u
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
    ((hf.norm.pow 2).intervalIntegrable _ _),intervalIntegral.integral_const,
    sub_zero,one_smul] at u
  simp only [Pi.pow_apply] at u
  change X^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left b p]

theorem left_trace {I I' : ℝ → ℂ} (h : ∀ s, HasDerivAt I (I' s) s)
    (u : Continuous I') : I 0 = ∫ t in (0:ℝ)..1, (t-1) • I' t + I t := by
  have a : Continuous I := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have d (t : ℝ) : HasDerivAt (fun s => (s-1) • I s) ((t-1) • I' t + I t) t := by
    have b := ((hasDerivAt_id t).sub_const 1).smul (h t)
    rw [one_smul] at b
    exact b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((((continuous_id.sub continuous_const).smul u).add a).intervalIntegrable _ _)]
  simp

theorem trace_apply {F : ℝ → ℂ} (hf : Continuous F)
    {C : ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖F t‖^2 ≤ C * cellPower k c t Z Q U) :
    ‖∫ t in (0:ℝ)..1, F t‖^2 ≤ 2*C * cellEnergy k c Z Q U := by
  apply (unit_norm_sq hf).trans
  apply (intervalIntegral.integral_mono_on zero_le_one
    ((hf.norm.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul (cellPower_continuous k c Z Q U)).intervalIntegrable _ _) h).trans_eq
  simp only [Pi.mul_apply,intervalIntegral.integral_const_mul,cellEnergy]
  ring

end KSVacuum.Uneven.Slab.Elliptic
