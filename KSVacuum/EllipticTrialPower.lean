import KSVacuum.EllipticTrial

/-!
# Orthogonal decomposition of an arbitrary finite-action slab path
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
open Filter
variable {F D' : ℝ → Fields N}
namespace Trial
variable (A : Trial k c Q U)

theorem action_add (hc : 0 < c) (x y z u v w : Nodes N) :
    actionPower c (x+u) (y+v) (z+w) =
      actionPower c x y z + (actionPower c u v w +
        (2*c⁻¹)*(((⟪x,u⟫_ℂ).re+(⟪y,v⟫_ℂ).re) + c^2 * (⟪z,w⟫_ℂ).re)) := by
  simp only [actionPower,norm_add_sq (𝕜 := ℂ),show ∀ z : ℂ, RCLike.re z = z.re by intro; rfl]
  field_simp
  ring

theorem error_electric (i : Fin 3) (t : ℝ) :
    component i N (A.V t) - difference k i N (component 2 N Q.field) =
      component i N (A.errorSpeed t) + slabVelocity k c t i Q U := by
  rw [errorSpeed,map_sub,← path_velocity]
  abel

theorem error_magnetic (t : ℝ) :
    magneticCurl k N (A.X t) = magneticCurl k N (A.remainder t) + magnetic k c t Q U := by
  rw [remainder,map_sub,path_curl,sub_add_cancel]

theorem power_split (hc : 0 < c) (t : ℝ) :
    trialPower k c Q A.X A.V t = freePower k c A.remainder A.errorSpeed t +
      (cellPower k c t univ Q U + (2*c⁻¹)*mixed k c Q U A.remainder A.errorSpeed t) := by
  rw [trialPower,A.error_electric,A.error_electric,A.error_magnetic,action_add hc]
  simp only [freePower,mixed,pair2,tangent,speed,Complex.add_re,cellPower,cut_univ,actionPower]

theorem integrable_mixed_term :
    IntervalIntegrable (fun t => (2*c⁻¹)*mixed k c Q U A.remainder A.errorSpeed t)
      MeasureTheory.volume 0 1 :=
  (integrable_mixed k c Q U A.ac_remainder A.error_deriv).const_mul _

theorem integrable_free (hc : 0 < c) :
    IntervalIntegrable (freePower k c A.remainder A.errorSpeed) MeasureTheory.volume 0 1 := by
  apply IntervalIntegrable.congr _ (A.finite.sub
    (((cellPower_continuous k c univ Q U).intervalIntegrable _ _).add A.integrable_mixed_term))
  intro t _
  simp only [A.power_split hc,add_sub_cancel_right]

def excess := (1/2:ℝ) * ∫ t in (0:ℝ)..1, freePower k c A.remainder A.errorSpeed t

theorem decomposition (hc : 0 < c) : A.value = A.excess + cellEnergy k c univ Q U := by
  have a := (cellPower_continuous k c univ Q U).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [value,funext (A.power_split hc),
    intervalIntegral.integral_add (A.integrable_free hc) (a.add A.integrable_mixed_term),
    intervalIntegral.integral_add a A.integrable_mixed_term,intervalIntegral.integral_const_mul,
    integral_mixed _ _ _ _ A.ac_remainder A.error_deriv A.zero_left A.zero_right,
    mul_zero,add_zero,mul_add,excess,cellEnergy]

theorem excess_nonneg (hc : 0 < c) : 0 ≤ A.excess := by
  apply mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ))
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  unfold freePower actionPower
  positivity

theorem lower (hc : 0 < c) : cellEnergy k c univ Q U ≤ A.value := by
  rw [A.decomposition hc]
  exact le_add_of_nonneg_left (A.excess_nonneg hc)

end Trial

end KSVacuum.Uneven.Slab.Elliptic
