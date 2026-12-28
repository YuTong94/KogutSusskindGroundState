import KSVacuum.ResolventChange
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiability from the two-point identities

At an endpoint all derivatives are understood within the interval.
Continuity of the centered operator and uniform separation give
continuity of both spectral operators. Their derivatives follow by
taking limits of difference quotients.
-/

noncomputable section
open Filter Set Topology
namespace KSVacuum.Adiabatic

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
  {A P R : ℝ → B} {L t : ℝ} {S : Set ℝ}

omit [NormedAlgebra ℝ B] in
theorem continuous_from_estimate {f : ℝ → B} (ha : ContinuousWithinAt A S t)
    (C : ℝ) (h : ∀ y ∈ S, ‖f y - f t‖ ≤ C * ‖A y - A t‖) :
    ContinuousWithinAt f S t := by
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  have p := (ha.tendsto.sub_const (A t)).norm.const_mul C
  rw [sub_self,norm_zero,mul_zero] at p
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (by filter_upwards [self_mem_nhdsWithin] with y hy; rw [dist_eq_norm]; exact h y hy) p

structure Separated (A P R : ℝ → B) (S : Set ℝ) (L : ℝ) : Prop where
  reduced : ∀ t ∈ S, Reduced (A t) (P t) (R t)
  projection : ∀ t ∈ S, ‖P t‖ ≤ 1
  inverse : ∀ t ∈ S, ‖R t‖ ≤ L

namespace Separated
variable (h : Separated A P R S L) (ht : t ∈ S)
include h ht

omit [NormedAlgebra ℝ B] in
theorem continuous (ha : ContinuousWithinAt A S t) :
    ContinuousWithinAt P S t ∧ ContinuousWithinAt R S t := by
  constructor
  · refine continuous_from_estimate ha (2*L) fun y hy => ?_
    exact (h.reduced _ ht).projection_lipschitz (h.reduced _ hy)
      (h.projection _ ht) (h.projection _ hy) (h.inverse _ ht) (h.inverse _ hy)
  · refine continuous_from_estimate ha (5*L^2) fun y hy => ?_
    exact (h.reduced _ ht).inverse_lipschitz (h.reduced _ hy)
      (h.projection _ ht) (h.projection _ hy) (h.inverse _ ht) (h.inverse _ hy)

theorem deriv_projection {D : B} (ha : HasDerivWithinAt A D S t) :
    HasDerivWithinAt P (dProj (P t) (R t) D) S t := by
  obtain ⟨p,r⟩ := h.continuous ht ha.continuousWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at ha ⊢
  have d : S \ {t} ⊆ S := sdiff_subset
  have a := ((ha.const_mul (R t)).mul (p.mono d).tendsto).neg
  have b := (ha.const_mul (P t)).mul (r.mono d).tendsto
  apply (a.sub b).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_module,slope_def_module,(h.reduced _ ht).change_projection (h.reduced _ hy.1)]
  simp only [mul_smul_comm,smul_mul_assoc]
  simp only [smul_sub,smul_neg]

theorem deriv_inverse {D : B} (ha : HasDerivWithinAt A D S t) :
    DifferentiableWithinAt ℝ R S t := by
  have p := h.deriv_projection ht ha
  have r := (h.continuous ht ha.continuousWithinAt).2
  rw [hasDerivWithinAt_iff_tendsto_slope] at ha p
  have d : S \ {t} ⊆ S := sdiff_subset
  have a := ((ha.const_mul (R t)).mul (r.mono d).tendsto).neg
  have b := p.mul (r.mono d).tendsto
  have k := (a.sub b).sub (p.const_mul (R t))
  apply HasDerivWithinAt.differentiableWithinAt
    (hasDerivWithinAt_iff_tendsto_slope.mpr (k.congr' _))
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_module,slope_def_module,slope_def_module,
    (h.reduced _ ht).change_inverse (h.reduced _ hy.1)]
  simp only [mul_smul_comm,smul_mul_assoc]
  simp only [smul_sub,smul_neg]

end Separated
end KSVacuum.Adiabatic
