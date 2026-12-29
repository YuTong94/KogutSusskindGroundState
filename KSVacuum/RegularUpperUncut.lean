import KSVacuum.RegularUpperInitial
import KSVacuum.RegularUpperTilt

/-!
# Normalizing an unrestricted exponential Wilson-moment estimate
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {L H R θ D γ J K : ℝ}

open TreeChart.RegularAction
namespace GridLevel
variable {φ : U.Links → ℝ≥0∞}

def MicroBound (U : GridLevel X Y c B β) (θ z D : ℝ) (φ : U.Links → ℝ≥0∞) :=
  ∀ x, φ x ≤ historyExp (D * U.sites - θ * wilson x / z)

variable (w : U.MicroBound θ z D φ)
include w

theorem MicroBound.finite (e : 0 ≤ θ) (b : 0 < z) : U.partition φ ≠ ⊤ := by
  have g (x : U.Links) : φ x ≤ historyExp (D * U.sites) :=
    (w x).trans (historyExp_le.mpr (sub_le_self _
      (div_nonneg (mul_nonneg e (wilson_nonneg x)) b.le)))
  have f : U.partition φ ≤ historyExp (D * U.sites) := by
    unfold partition
    simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ := U.haar) g
  exact (f.trans_lt (historyExp_ne _).lt_top).ne

theorem MicroBound.charge :
    (∫⁻ x, U.tilt θ z x * φ x ∂U.haar) ≤ historyExp (D * U.sites) := by
  have g (x : U.Links) : U.tilt θ z x * φ x ≤ historyExp (D * U.sites) := by
    refine (mul_le_mul_right (w x) _).trans_eq ?_
    rw [tilt,← historyExp_add,add_comm,sub_add_cancel]
  simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ := U.haar) g

variable (h : U.InitialEstimate ρ z G R H φ) (m : Measurable φ)
  (p : 0 < α) (b : 0 < z) (u : z ≤ 1) (s : Series.Admissible G α C)
  (q : 0 < γ) (a : Assignment U.D γ J K) (v : MomentReady ρ z)
include h m p b u s q a v

theorem InitialEstimate.unrestricted (e : 0 ≤ H)
    (r : D * U.sites - R ≤ L * U.sites * log (2/z)) :
    (∫⁻ x, U.tilt θ z x ∂U.law φ) ≤
      historyExp ((L + H + upperPrice α C γ J + 3 * ballPrice ballChart) *
        U.sites * log (2/z)) := by
  have f := law_bound m (U.tilt_measurable θ z) MeasurableSet.univ
    (K := historyExp ((L + H + upperPrice α C γ J + 3 * ballPrice ballChart) *
      U.sites * log (2/z)))
  simp only [Measure.restrict_univ] at f
  refine f (w.charge.trans (le_trans ?_ (mul_le_mul_right (h.mass m p b u s q a v e) _)))
  rw [← historyExp_add,historyExp_le]
  linarith only [r]

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
