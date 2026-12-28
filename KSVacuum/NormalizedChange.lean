import KSVacuum.BoundedChange

/-!
# Conversion from the unnormalized action to the two comparison costs
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {Ω T B : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace B]
  {μ : Measure T} {ν : Measure Ω} {C E U V L : ℝ}

namespace Change

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] {W : Set Ω}
    (d : Change μ (ν.restrict W) C E) {A : Set Ω} {S : Set T}

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem pullback (hf : ∀ᵐ z ∂μ, d.decode z ∈ A ↔ z ∈ S) :
    μ.real (d.decode ⁻¹' A) = μ.real S :=
  measureReal_congr hf

omit [IsFiniteMeasure ν] in
theorem source (hp : 0 < ν.real univ) (hZ : exp (C-E-L) ≤ ν.real univ)
    (hu : 2*E+L ≤ U) (hA : MeasurableSet A) (hf : ∀ᵐ z ∂μ, d.decode z ∈ A ↔ z ∈ S) :
    ν.real (A ∩ W) / ν.real univ ≤ exp U * μ.real S := by
  have z := (d.compare hA).2
  rw [measureReal_restrict_apply hA,d.pullback hf] at z
  rw [div_le_iff₀ hp,mul_right_comm]
  refine z.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  exact le_trans (by rw [← exp_add,exp_le_exp]; linarith)
    (mul_le_mul_of_nonneg_left hZ (exp_pos U).le)

theorem target (hp : 0 < ν.real univ) (hZ : ν.real univ ≤ 2 * exp (C+E))
    (hv : 2*E+log 2 ≤ V) (hA : MeasurableSet A) (hf : ∀ᵐ z ∂μ, d.decode z ∈ A ↔ z ∈ S) :
    exp (-V) * μ.real S ≤ ν.real A / ν.real univ := by
  have z := (d.compare hA).1
  rw [measureReal_restrict_apply hA,d.pullback hf] at z
  rw [le_div_iff₀ hp,mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    (z.trans (measureReal_mono inter_subset_left))
  apply (mul_le_mul_of_nonneg_left hZ (exp_pos (-V)).le).trans
  conv_lhs => rw [← exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

end Change
end KSVacuum.Bands
