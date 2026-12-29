import KSVacuum.MicroEulerClassical

/-!
# Boundary term and supporting inequality with the final field allowed to move
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

def endpointTerm (w B C : RealField N M) : ℝ :=
  ∑ e, flux 1 (w e) (C e - B e)

theorem endpointTerm_self (w B : RealField N M) : endpointTerm w B B = 0 := by
  simp [endpointTerm,flux]

theorem charge_endpoint {a : RealPath N M} (x : Rate p w) (y : Rate w a)
    (h : Competitor A C v z) (f : p 0 = A) (g : p 1 = B) :
    (∫ t in (0:ℝ)..1, charge p w v t) = endpointTerm (w 1) B C := by
  unfold charge
  rw [intervalIntegral.integral_finsetSum (fun e _ => boundary_integrable x y h e)]
  apply sum_congr rfl
  intro e _
  have k : AbsolutelyContinuousOnInterval (boundary p w v e) 0 1 :=
    flux_absolute (component_ac y.absolute e)
      ((component_ac h.regular e).sub (component_ac x.absolute e))
  rw [k.integral_deriv_eq_sub]
  change flux 1 (extend w ((1:I):ℝ) e) (extend v ((1:I):ℝ) e - extend p ((1:I):ℝ) e) -
    flux 0 (extend w ((0:I):ℝ) e) (extend v ((0:I):ℝ) e - extend p ((0:I):ℝ) e) = _
  simp only [extend_val,h.last,h.first,f,g]
  simp [flux]

theorem Near.endpoint (h : Near r A B (uniform N M m)) (u : Short r) (a : 0 ≤ m)
    (k : Competitor A C v z) :
    endpointTerm (tangent r A B (uniform N M m) 1) B C ≤ action m v z - cost r m A B := by
  have d := h.solves
  have l := h.solves.field_bound h.first u h.speed
  have e := comparison_with_boundary (h.competitor u) k d.path d.equation a
    (h.small_mass u a) (fun t i =>
      (radial_bound ((ContinuousMap.norm_coe_le_norm _ t).trans l) h.weight.le
        ((ContinuousMap.norm_coe_le_norm _ t).trans h.speed) i).trans u.radial)
  rw [charge_endpoint d.path d.equation k d.first d.last] at e
  exact (le_add_of_nonneg_right (separation_integral _ _)).trans e

end KSVacuum.Physical.MicroEuler
