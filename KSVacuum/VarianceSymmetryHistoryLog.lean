import KSVacuum.VarianceSymmetryHistoryPush
import KSVacuum.VarianceSymmetryTerminal

/-!
# A Borel error version of the first telescope and the terminal degree truncation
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

namespace GridLevel
variable (U : GridLevel X Y c B β)

theorem assigned_measurable : Measurable (fun x : U.Links => classicalPart U.D x) := by
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun v _ => ?_
  have d (i : Exhaustion.Index) : Continuous (fun u : U.Links => datum (root v) u a i) :=
    Complex.continuous_ofReal.comp ((continuous_apply a).comp (angle_continuous _ _ _))
  exact Complex.continuous_re.measurable.comp (Measurable.tsum
    (f := fun j (u : U.Links) => Exhaustion.Energy.Flow.term (U.D.matrix (root v))
      (datum (root v) u a) (datum (root v) u a) j)
    fun j => ((Complex.continuous_conj.comp (d j.1)).mul ((d j.2).mul continuous_const)).measurable)

theorem energy_measurable (G : Entries) (z : ℝ) : Measurable (U.energy G z) := by
  unfold energy Series.action classicalEnergy
  refine (measurable_const.mul (U.assigned_measurable.add (measurable_const.mul ?_))).add ?_
  · exact Finset.measurable_fun_sum _ fun r _ => term_measurable (G 0 r)
  exact Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul (Finset.measurable_fun_sum (Icc 2 (10-2*j)) fun r _ => term_measurable (G j r))

def errorLog (G : Entries) (z S : ℝ) (φ : U.Links → ℝ≥0∞) (x : U.Links) :=
  log (φ x).toReal - (S-U.energy G z x)

variable {U} {φ : U.Links → ℝ≥0∞} {x : U.Links} (h : U.Tracked ρ z G S E φ)
include h

theorem Tracked.error_measurable : Measurable (U.errorLog G z S φ) :=
  h.measurable.ennreal_toReal.log.sub (measurable_const.sub (U.energy_measurable G z))

theorem Tracked.error_exact (a : x ∈ U.good ρ z) :
    φ x = historyExp (S-U.energy G z x + U.errorLog G z S φ x) ∧
      |U.errorLog G z S φ x| ≤ E := by
  refine ⟨?_,h.log_bound a⟩
  rw [errorLog,add_comm _ (_ - _),sub_add_cancel]
  exact h.exact a

theorem Tracked.terminal (a : x ∈ U.good ρ z) (p : 0 < α) (t : 0 < z) (u : z ≤ 1)
    (b : Series.Admissible G α C) :
    |log (φ x).toReal - (S - z⁻¹ * classicalPart U.D x)| ≤
      E + terminalPrice α C ρ * U.sites * z^((47:ℝ)/100) := by
  refine (abs_sub_le _ (S-U.energy G z x) _).trans (add_le_add (h.log_bound a) ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact terminal_action a p t u b U.D

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
