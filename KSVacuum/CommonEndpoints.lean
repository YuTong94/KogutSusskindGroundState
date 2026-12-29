import KSVacuum.EventFraction

/-!
# Separate marginal densities of the two regular endpoint measures

The input can be any measurable event on the full space of histories.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Transfer

variable {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure T}

structure Endpoints (μ : Measure Ω) (ν : Measure T) where
  left : T → Ω
  right : T → Ω
  first : MeasurePreserving left ν μ
  last : MeasurePreserving right ν μ
  regular : Set T
  meas : MeasurableSet regular

namespace Endpoints
variable (e : Endpoints μ ν)

def fraction (f : T → Ω) := Retention.fraction ((ν.restrict e.regular).map f) μ

def rootFraction (f : T → Ω) : Retention Ω where
  w x := √((e.fraction f).w x)
  meas := (e.fraction f).meas.sqrt
  bounds x := ⟨sqrt_nonneg _,sqrt_le_one.mpr ((e.fraction f).bounds x).2⟩

def retain := (e.fraction e.left).common (e.fraction e.right)

variable [IsFiniteMeasure μ]

theorem at_plane {f : T → Ω} (h : MeasurePreserving f ν μ) {A : Set Ω}
    (m : MeasurableSet A) :
    (∫ x in A, (e.fraction f).w x ∂μ) = ν.real (f ⁻¹' A ∩ e.regular) := by
  have t : (ν.restrict e.regular).map f ≤ μ :=
    (Measure.map_mono Measure.restrict_le_self h.measurable).trans_eq h.map_eq
  rw [fraction,Retention.fraction_test t,Measure.real,Measure.map_apply h.measurable m,
    Measure.restrict_apply (h.measurable m)]
  rfl

theorem root_mass {f : T → Ω} (h : MeasurePreserving f ν μ) {A : Set Ω}
    (m : MeasurableSet A) :
    (∫ x in A, (e.rootFraction f).w x ^ 2 ∂μ) = ν.real (f ⁻¹' A ∩ e.regular) := by
  rw [← e.at_plane h m]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    sq_sqrt ((e.fraction f).bounds x).1)

theorem under {A : Set Ω} (m : MeasurableSet A) :
    (∫ x in A, e.retain.w x ^ 2 ∂μ) ≤ ν.real (e.left ⁻¹' A ∩ e.regular) ∧
    (∫ x in A, e.retain.w x ^ 2 ∂μ) ≤ ν.real (e.right ⁻¹' A ∩ e.regular) := by
  rw [← e.at_plane e.first m,← e.at_plane e.last m]
  simp_rw [retain,Retention.common_square]
  have a := (e.fraction e.left).integrable (μ.restrict A)
  have b := (e.fraction e.right).integrable (μ.restrict A)
  exact ⟨integral_mono (a.inf b) a (fun _ => min_le_left _ _),
    integral_mono (a.inf b) b (fun _ => min_le_right _ _)⟩

theorem lower [IsFiniteMeasure ν] :
    ν.real univ - 2 * ν.real e.regularᶜ ≤ ∫ x, e.retain.w x ^ 2 ∂μ := by
  apply le_trans _ (Retention.common_cost (μ := μ) (e.fraction e.left) (e.fraction e.right))
  have a := e.at_plane e.first MeasurableSet.univ
  have b := e.at_plane e.last MeasurableSet.univ
  have c := e.first.measureReal_preimage MeasurableSet.univ.nullMeasurableSet
  simp only [preimage_univ,univ_inter,setIntegral_univ] at a b c
  linarith [measureReal_add_measureReal_compl (μ := ν) e.meas]

end Endpoints
end KSVacuum.Transfer
