import KSVacuum.MicroEulerRate

/-!
# Restriction of the path equation to an initial time interval
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E]
  {p w : C(I,E)}

def segment (a : I) (p : C(I,E)) : C(I,E) :=
  ⟨fun t => p (a*t),p.continuous.comp (continuous_const.mul continuous_id)⟩

theorem segment_apply (a : I) (p : C(I,E)) (t : I) : segment a p t = p (a*t) := rfl

theorem segment_norm (a : I) (p : C(I,E)) : ‖segment a p‖ ≤ ‖p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => p.norm_coe_le_norm (a*t)

variable [NormedSpace ℝ E]

theorem segment_scaled_bound (a : I) (p : C(I,E)) : ‖(a:ℝ) • segment a p‖ ≤ ‖p‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun t => ?_
  change ‖(a:ℝ) • p (a*t)‖ ≤ ‖p‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.2.2).trans (p.norm_coe_le_norm (a*t))

theorem Rate.segment_rate (d : Rate p w) (a : I) :
    Rate (segment a p) ((a:ℝ) • segment a w) := by
  intro t
  have b : HasDerivWithinAt (fun x : ℝ => (a:ℝ)*x) (a:ℝ) I (t:ℝ) := by
    simpa only [mul_one] using ((hasDerivAt_id' (t:ℝ)).const_mul (a:ℝ)).hasDerivWithinAt (s := (I : Set ℝ))
  have c := (d (a*t)).scomp_of_eq (t:ℝ) b (fun _ hx => unitInterval.mul_mem a.2 hx) rfl
  refine c.congr_of_mem ?_ t.2
  intro x hx
  simp only [Function.comp_apply,extend,Set.projIcc_of_mem zero_le_one hx,
    Set.projIcc_of_mem zero_le_one (unitInterval.mul_mem a.2 hx)]
  rfl

theorem Rate.scale (d : Rate p w) (a : ℝ) : Rate (a • p) (a • w) := by
  intro t
  exact (d t).const_smul a

end KSVacuum.Physical.MicroEuler
