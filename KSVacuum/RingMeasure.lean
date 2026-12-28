import KSVacuum.ChainIntegral

/-!
# The finite measure obtained by closing the heat chain
-/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
namespace KSVacuum.TimeRing

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ}

namespace Transition
variable (K : Transition μ)

def closed (n : ℕ) := (base μ n).withDensity fun z => ENNReal.ofReal (K.ring z)

instance [IsProbabilityMeasure μ] (n : ℕ) : IsFiniteMeasure (K.closed n) :=
  isFiniteMeasure_withDensity_ofReal K.ring_integrable.hasFiniteIntegral

theorem integral_closed (F : Paths Ω n → ℝ) :
    ∫ z, F z ∂K.closed n = ∫ z, K.ring z * F z ∂base μ n := by
  rw [closed,integral_withDensity_eq_integral_toReal_smul K.ring_measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (K.ring_nonneg _),smul_eq_mul]

theorem reindex [NeZero n] (i : Fin n) (z : Paths Ω n) :
    K.ring (fun j => z (j+i)) = K.ring z := by
  rw [ring,ring,← Equiv.prod_comp (Equiv.addRight i)
    (fun a => K.k (z a) (z (finRotate n a)))]
  apply Finset.prod_congr rfl
  intro j _
  simp only [finRotate_apply,Equiv.coe_addRight,add_right_comm j 1 i]

variable [IsProbabilityMeasure μ]

theorem stationary [NeZero n] (f g : Ω → ℝ) (i : Fin n) :
    ∫ z, times f z * g (z i) ∂K.closed n =
      ∫ z, times f z * g (z 0) ∂K.closed n := by
  have e := (measurePreserving_piCongrLeft (fun _ : Fin n => μ) (Equiv.addRight i)).symm
  rw [K.integral_closed,K.integral_closed]
  unfold base
  conv_rhs => rw [← e.integral_comp']
  apply integral_congr_ae
  filter_upwards [] with z
  have a : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Ω) (Equiv.addRight i)).symm z =
      fun j => z (j+i) := rfl
  rw [a,K.reindex]
  simp only [zero_add]
  have b := Equiv.prod_comp (Equiv.addRight i) (fun j => f (z j))
  exact congrArg (fun r => K.ring z * (r * g (z i))) b.symm

theorem weighted_integrable {f g : Ω → ℝ} {C : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg' : ∀ x, ‖g x‖ ≤ C) (i : Fin n) :
    Integrable (fun z => times f z * g (z i)) (K.closed n) := by
  refine (integrable_const C).mono'
    ((times_meas hf).mul (hg.comp (measurable_pi_apply i))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  change ‖times f z * g (z i)‖ ≤ C
  rw [norm_mul,Real.norm_of_nonneg (times_bound hf' z).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (times_bound hf' z).2).trans (hg' _)

theorem close_integral {f g : Ω → ℝ} {C : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg' : ∀ x, ‖g x‖ ≤ C) (n : ℕ) :
    ∫ z, times f z * g (z 0) ∂K.closed (n+1) =
      ∫ x, (f x*g x) * K.through f n x x ∂μ := by
  have h := K.weighted_integrable hf hg hf' hg' (0 : Fin (n+1))
  rw [closed,integrable_withDensity_iff_integrable_smul' K.ring_measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simp only [ENNReal.toReal_ofReal (K.ring_nonneg _),smul_eq_mul] at h
  rw [K.integral_closed,integral_cons h]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [through,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [times_cons,K.chain_ring,Fin.cons_zero]
  ring

end Transition
end KSVacuum.TimeRing
