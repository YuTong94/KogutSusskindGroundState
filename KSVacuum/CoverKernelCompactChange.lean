import KSVacuum.CoverKernelCompactWeighted
import KSVacuum.VarianceSymmetryHistoryBounded
import KSVacuum.RegularUpperPressureRun

/-!
# Exact changes of variables on the fine field rather than auxiliary paths
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Set

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ H R E : ℝ}
  {t : GridRun X Y c B β n} {G : Entries} {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}
  (s : t.HistorySteps α A ρ z (t.lists α A G) (t.scalars α A G z) (t.charges α A ρ))
  {φ : (t.level 0).Links → ℝ≥0∞}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {e : Ω ≃ᵐ (t.level 0).Links}
  (w : MeasurePreserving e ν ((t.level 0).haar.withDensity φ))
  (p : 0 < z 0) (uses : t.Uses W) (m : Measurable φ) (d : 0 ≤ H)
  (h : (t.level 0).InitialEstimate ρ (z 0) G R H φ)
  (raw : ∀ x, |(t.level n).energy (t.lists α A G n) (z n) x| +
    4 * (H + windowCharge W α A B β ρ) * (t.level n).sites * z n ^ 4 ≤ E)

include w p uses m d h raw

/-- The unnormalized comparison for the field sampled by the physical circle.
The decoding map is the inverse identification of its microscopic bonds. -/
theorem HistorySteps.change :
    ∃ d : Bands.Change (s.lawAt 0) (ν.restrict (e ⁻¹' t.passes z ρ n le_rfl))
      (t.leadingScalar α A G z R) E, d.decode = e.symm := by
  obtain ⟨ε,mε,bε,k⟩ := t.bounded_ratio p le_rfl uses s m d h
  let a : t.Path → ℝ := fun q => (t.level n).energy (t.lists α A G n) (z n) (q n) - ε q
  have ma : Measurable a := (((t.level n).energy_measurable _ _).comp
    (measurable_pi_apply n)).sub mε
  have v := w.restrict_preimage (t.passes_measurable z ρ le_rfl)
  rw [restrict_withDensity (t.passes_measurable z ρ le_rfl)] at v
  rw [HistorySteps.lawAt,t.interval_zero]
  refine descend_change (measurable_pi_apply 0) (t.record_measurable le_rfl)
    (fun x => t.record_apply le_rfl x (Nat.zero_le _)) (v.symm e) ma ?_ ?_
  · filter_upwards [ae_restrict_mem (t.pathTests_measurable z ρ n)] with q hq
    exact (abs_sub _ _).trans ((add_le_add le_rfl (bε q hq)).trans (raw (q n)))
  have u := k 1 univ MeasurableSet.univ
  simp only [inv_one,one_mul,one_smul,univ_inter,Measure.restrict_univ] at u
  refine Eq.trans (withDensity_congr_ae ?_) u
  exact Filter.Eventually.of_forall fun q => by
    apply congrArg historyExp
    dsimp only [a,leadingScalar]
    ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
