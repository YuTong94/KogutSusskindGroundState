import KSVacuum.EllipticCoverEnergyFlowBoundary

/-!
# Exact nonnegative excess of any absolutely continuous cover competitor
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

variable (k : ℕ) {c t : ℝ} (X Y : Fields₂)
variable {F V : ℝ → Fields₂}
variable {k : ℕ} {X Y : Fields₂} (A : Path k c X)

theorem intensity_sub (hc : 0 < c) (U V : Fields₂) :
    intensity c (U-V) = intensity c U + intensity c V - (2*c⁻¹) * cross c U V := by
  simp only [intensity,cross,tangentPair,Pi.sub_apply,Complex.add_re,norm_sub_sq (𝕜 := ℂ),
    RCLike.re_to_complex]
  field_simp
  ring

def Path.error (u : ℝ) := strength k (A.field u) (A.rate u) - inside axes k c u X

theorem Path.error_power (hc : 0 < c) :
    (fun t => intensity c (A.error t)) = fun t =>
      intensity c (strength k (A.field t) (A.rate t)) + intensity c (inside axes k c t X) -
      2*c⁻¹ * (powerPair k c t X (A.field t) (A.rate t)).re := by
  funext t
  rw [Path.error,intensity_sub hc,cross_pair]

theorem Path.error_finite (hc : 0 < c) :
    IntervalIntegrable (fun t => intensity c (A.error t)) MeasureTheory.volume 0 1 := by
  rw [A.error_power hc]
  exact (A.finite.add ((intensity_cont k X c).intervalIntegrable _ _)).sub
    ((A.integrable_pair X).const_mul _)

def Path.excess := (∫ t in (0:ℝ)..1, intensity c (A.error t))/2

theorem Path.decomposition (hc : 0 < c) :
    A.value = Energy.action axes k c X + A.excess := by
  have w := optimal_value k X hc
  rw [Path.value] at w
  simp only [optimal,reduced_strength] at w
  have b := (intensity_cont k X c).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [Path.excess,A.error_power hc,intervalIntegral.integral_sub (A.finite.add b)
    ((A.integrable_pair X).const_mul _),intervalIntegral.integral_add A.finite b,
    intervalIntegral.integral_const_mul,mul_assoc, A.integral_pair hc,Path.value]
  rw [Energy.action] at w ⊢
  linarith

theorem intensity_nonneg (hc : 0 < c) (X : Fields₂) : 0 ≤ intensity c X := by
  unfold intensity
  positivity

theorem Path.lower (hc : 0 < c) : Energy.action axes k c X ≤ A.value := by
  rw [A.decomposition hc]
  exact le_add_of_nonneg_right (div_nonneg
    (intervalIntegral.integral_nonneg zero_le_one (fun t _ => intensity_nonneg hc _)) (by norm_num))

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
