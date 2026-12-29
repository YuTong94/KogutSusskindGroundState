import KSVacuum.EllipticSegmentVariation

/-!
# Orthogonal action decomposition at two time scales
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {P D : Slice N} {s : ℝ} {Z : Finset (Site N)}
namespace Segment
variable (B : Segment k r c Q U)

variable (A : Trial r c P D) (v : Nodes N)

def power (Z : Finset (Site N)) (t : ℝ) := B.width^2 * cellPower k c (B.clock t) Z Q U

def portion (Z : Finset (Site N)) := (1/2:ℝ) * ∫ t in (0:ℝ)..1, B.power Z t

theorem power_continuous (Z : Finset (Site N)) : Continuous (B.power Z) :=
  continuous_const.mul ((cellPower_continuous k c Z Q U).comp B.time_cont)

theorem power_eq (Z : Finset (Site N)) (t : ℝ) :
    actionPower c (cut Z ((B.width:ℂ) • B.E 0 t)) (cut Z ((B.width:ℂ) • B.E 1 t))
      (cut Z ((B.width:ℂ) • B.M t)) = B.power Z t := by
  simp only [power,E,M,cellPower,actionPower,cut_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos B.level.radius]
  ring

theorem portion_eq (Z : Finset (Site N)) :
    B.portion Z = B.width * ((1/2:ℝ) * ∫ t in B.start..B.start+B.width, cellPower k c t Z Q U) := by
  unfold portion power
  rw [intervalIntegral.integral_const_mul]
  have i := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1)
    (fun t => cellPower k c t Z Q U) B.level.radius.ne' B.start
  simp only [mul_zero,add_zero,mul_one,smul_eq_mul] at i
  unfold clock
  rw [i]
  have h := B.level.radius
  field_simp

theorem split (hc : 0 < c) (t : ℝ) :
    trialPower r c P A.X A.V t = freePower r c (B.gap A v) (B.change A) t +
      (B.power univ t + (2*B.width*c⁻¹)*B.mixed (B.gap A v) (B.change A) t) := by
  rw [trialPower,B.electric,B.electric,B.magnetic_eq A v,Trial.action_add hc,← B.power_eq]
  simp only [freePower,mixed,pair2,tangent,Complex.add_re,cut_univ,inner_smul_right,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem integrable_mix : IntervalIntegrable
    (fun t => (2*B.width*c⁻¹)*B.mixed (B.gap A v) (B.change A) t) MeasureTheory.volume 0 1 :=
  (B.work_integrable (B.gap_ac A v) (B.gap_deriv A v)).const_mul _

theorem integrable_gap (hc : 0 < c) :
    IntervalIntegrable (freePower r c (B.gap A v) (B.change A)) MeasureTheory.volume 0 1 := by
  apply IntervalIntegrable.congr _ (A.finite.sub
    (((B.power_continuous univ).intervalIntegrable _ _).add (B.integrable_mix A v)))
  intro t _
  simp only [B.split A v hc,add_sub_cancel_right]

def excess := (1/2:ℝ) * ∫ t in (0:ℝ)..1, freePower r c (B.gap A v) (B.change A) t

theorem nonneg (hc : 0 < c) : 0 ≤ B.excess A v := by
  apply mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ))
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  unfold freePower actionPower
  positivity

theorem decomposition (hc : 0 < c) : A.value = B.excess A v + B.portion univ +
    B.width*c⁻¹*(boundary k r c (B.start+B.width) Q U D (v + step Q P) -
      boundary k r c B.start Q U P v) := by
  have a := (B.power_continuous univ).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [Trial.value,funext (B.split A v hc),
    intervalIntegral.integral_add (B.integrable_gap A v hc) (a.add (B.integrable_mix A v)),
    intervalIntegral.integral_add a (B.integrable_mix A v),intervalIntegral.integral_const_mul,
    B.work_integral (B.gap_ac A v) (B.gap_deriv A v),B.begin_work,B.end_work,
    portion,excess]
  ring

end Segment

end KSVacuum.Uneven.Slab.Elliptic
