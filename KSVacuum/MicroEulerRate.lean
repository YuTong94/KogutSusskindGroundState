import KSVacuum.MicroEulerVelocity

/-!
# The integrated path equation, with one-sided derivatives at both endpoints
-/

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p w f : C(I,E)}

def Rate (p w : C(I,E)) : Prop :=
  ∀ t : I, HasDerivWithinAt (extend p) (w t) I (t:ℝ)

theorem Rate.interior (h : Rate p w) {t : ℝ} (m : 0 < t) (u : t < 1) :
    HasDerivAt (extend p) (extend w t) t := by
  let v : I := ⟨t,m.le,u.le⟩
  have e := (h v).hasDerivAt (Icc_mem_nhds m u)
  change HasDerivAt (extend p) (extend w v) (v:ℝ)
  rwa [extend_val]

variable [CompleteSpace E]

theorem Rate.integrate (h : Rate p w) (a b : I) (e : a ≤ b) :
    (∫ x in (a:ℝ)..(b:ℝ), extend w x) = p b - p a := by
  conv_rhs => rw [← extend_val p b,← extend_val p a]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le e
    (extend_cont p).continuousOn (fun x hx =>
      h.interior (a.2.1.trans_lt hx.1) (hx.2.trans_le b.2.2))
    ((extend_cont w).intervalIntegrable _ _)

theorem Rate.recover (h : Rate p w) : p = position (p 0) w := by
  apply ContinuousMap.ext
  intro t
  have d : primitive w t = p t - p 0 := h.integrate 0 t t.2.1
  rw [position,_root_.add_apply,constantL_apply,d]
  abel

theorem Rate.change (h : Rate p w) (a b : I) (e : a ≤ b) :
    ‖p b - p a‖ ≤ ‖w‖ * ((b:ℝ)-a) := by
  rw [← h.integrate a b e]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ _ => w.norm_coe_le_norm _)).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b from e))])

variable (A B : E) (f w : C(I,E))

theorem position_rate : Rate (position A w) w := by
  intro t
  have h := (accum_deriv w t).const_add A
  rw [extend_val] at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ t.2
  intro x hx
  rw [extend,Set.projIcc_of_mem zero_le_one hx]
  rfl

theorem velocity_rate : Rate (velocity A B f) f := by
  intro t
  have h := ((accum_deriv f t).sub_const (primitive (primitive f) 1)).const_add (B-A)
  rw [extend_val] at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ t.2
  intro x hx
  rw [extend,Set.projIcc_of_mem zero_le_one hx]
  rfl

end KSVacuum.Physical.MicroEuler
