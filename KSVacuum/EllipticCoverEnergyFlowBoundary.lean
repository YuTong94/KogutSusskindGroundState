import KSVacuum.EllipticCoverEnergyFlowPath

/-!
# The mixed integral of any finite-action test path depends only on its endpoints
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

theorem SamePair.pair {U V : Fields₂} (h : SamePair U V) (Z : Fields₂) :
    tangentPair U Z = tangentPair V Z := by rw [tangentPair,tangentPair,h.1,h.2]

theorem Path.integrable_pair (Y : Fields₂) :
    IntervalIntegrable (fun t => (powerPair k c t Y (A.field t) (A.rate t)).re)
      MeasureTheory.volume 0 1 := by
  apply (abs_work k Y c A.ac).intervalIntegrable_deriv.congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [A.deriv] with u h r
  exact (work_re_deriv k Y c (h (Set.uIoc_subset_uIcc r))).deriv

theorem Path.integral_pair (hc : 0 < c) (Y : Fields₂) :
    c⁻¹ * (∫ t in (0:ℝ)..1, (powerPair k c t Y (A.field t) (A.rate t)).re) =
      (Energy.work X (operator axes k c Y)).re := by
  have w := (abs_work k Y c A.ac).integral_deriv_eq_sub
  rw [terminal_hilbert k hc,A.right.pair,A.left.pair] at w
  have z : inside axes k c 0 Y = initial axes k c Y := start _ _
  rw [z] at w
  rw [← boundary_pair k X Y hc,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.sub_re,← w]
  apply congrArg (c⁻¹ * ·)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [A.deriv] with u h r
  exact (work_re_deriv k Y c (h (Set.uIoc_subset_uIcc r))).deriv.symm

def cross (c : ℝ) (U V : Fields₂) :=
  (tangentPair U V).re + c^2 * (⟪U 2,V 2⟫_ℂ).re

theorem cross_pair (F V Y : Fields₂) (c t : ℝ) :
    cross c (strength k F V) (inside axes k c t Y) = (powerPair k c t Y F V).re := by
  rw [powerPair,Complex.add_re,Complex.re_ofReal_mul]
  rfl

theorem cross_self (hc : 0 < c) (U : Fields₂) : c⁻¹ * cross c U U = intensity c U := by
  rw [cross,tangentPair,Complex.add_re]
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq,intensity]
  field_simp

theorem optimal_value (k : ℕ) (X : Fields₂) (hc : 0 < c) :
    (optimal k X hc).value = Energy.action axes k c X := by
  rw [Path.value,Energy.action,← (optimal k X hc).integral_pair hc,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← cross_pair]
  change intensity c (strength k (reduced k c X t) (inside axes k c t X)) =
    c⁻¹ * cross c (strength k (reduced k c X t) (inside axes k c t X)) _
  rw [reduced_strength,cross_self hc]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
