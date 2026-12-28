import KSVacuum.PinHeatOrder
import KSVacuum.SlabMass

/-!
# Comparison of squared kernel masses on arbitrary rectangles
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

open Set Real

namespace Rows
variable (r k : Rows μ) (a : ℝ)

def Below := ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, a * r.full x y ≤ k.full x y

variable {r k a}

theorem full_pos (r : Rows μ) : ∀ᵐ x ∂μ, 0 ≤ r.full x :=
  r.nonneg.and r.restrict |>.mono fun _ e => e.1.trans e.2

theorem full_point (r : Rows μ) : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ r.full x y :=
  r.full_pos.mono fun _ h => (Lp.coeFn_nonneg _).mpr h

theorem Below.section_le (h : r.Below k a) (ha : 0 ≤ a) (B : Set Ω) :
    ∀ᵐ x ∂μ, a^2 * (∫ y in B, r.full x y ^ 2 ∂μ) ≤ ∫ y in B, k.full x y ^ 2 ∂μ := by
  filter_upwards [h,r.full_point] with x t hp
  rw [← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp _).integrable_sq.integrableOn.integrable.const_mul _)
    (Lp.memLp _).integrable_sq.integrableOn.integrable (ae_restrict_of_ae ?_)
  filter_upwards [t,hp] with y e p
  change a^2 * r.full x y ^2 ≤ _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha p) e _

theorem Below.norm_le (h : r.Below k a) (ha : 0 ≤ a) :
    ∀ᵐ x ∂μ, a^2 * ‖r.full x‖^2 ≤ ‖k.full x‖^2 := by
  simpa only [setIntegral_univ,Expansion.mass] using h.section_le ha univ

theorem Below.joint_le (h : r.Below k a) (ha : 0 ≤ a) (A : Set Ω)
    {B : Set Ω} (hb : MeasurableSet B) :
    a^2 * r.joint A B ≤ k.joint A B := by
  rw [joint,joint,← integral_const_mul]
  exact integral_mono_ae ((row_square_integrable r.fullL2 hb).integrableOn.integrable.const_mul _)
    (row_square_integrable k.fullL2 hb).integrableOn (ae_restrict_of_ae (h.section_le ha _))

theorem joint_nn (r : Rows μ) (A B : Set Ω) : 0 ≤ r.joint A B :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

end Rows
end KSVacuum.Transfer
