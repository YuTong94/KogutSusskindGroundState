import KSVacuum.CoverKernelFineCosts
import KSVacuum.CoverKernelFineDensity

/-!
# A restricted action on physical terminal bonds from the exact logarithmic bounds
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z x S E H : ℝ}
  {U : GridLevel X Y c B β} {G : Entries}
  {φ : U.Links → ℝ≥0∞} (h : U.Tracked ρ z G S E φ)
  (r : U.TraceData) (p : 0 < α) (b : 0 < z) (d : Series.Admissible G α A)
  (w : ReadyBounds α A B β ρ z)
variable {n l : ℕ} {J : ℝ}
  (q : E ≤ H * U.sites) (e : U.Links ≃ᵐ Terminal n l)
  (m : MeasurePreserving e U.haar (product probability (Bond n l)))
  (a : ∀ y, e y ∈ box (Bond n l) x ↔ y ∈ box (Rect.Edge U.N U.M U.T) x)
  (u : x^2 ≤ √z) (v : terminalCost α A B β H * U.sites ≤ J)
include h r p b d w q m a u v

theorem restricted_action :
    ∃ D : RestrictedAction (Bond n l) x J, (U.haar.withDensity φ).map e = D.law S := by
  have k (y) (g : y ∈ box (Bond n l) x) : e.symm y ∈ U.smallLinks z := by
    apply box_small u
    exact (a (e.symm y)).mp (by rwa [e.apply_symm_apply])
  let D : RestrictedAction (Bond n l) x J := {
    good := e.symm ⁻¹' U.good ρ z
    measurable := e.symm.measurable (U.good_closed ..).measurableSet
    includes := fun y g => U.smallLinks_good w.2.1 (k y g)
    action := fun y => S - log (φ (e.symm y)).toReal
    borel := measurable_const.sub (h.measurable.ennreal_toReal.log.comp e.symm.measurable)
    floor := fun y g => (neg_le_neg v).trans (cost_floor h r p b d w q (e.symm y) g)
    ceiling := fun y g => (cost_ceiling h r p b d w q (e.symm y) (k y g)).trans v }
  refine ⟨D,(weighted m (g := D.good.indicator
    (fun y => ENNReal.ofReal (exp (S-D.action y)))) ?_).map_eq⟩
  intro y
  by_cases t : y ∈ U.good ρ z
  · have z₀ : e y ∈ D.good := by
      change e.symm (e y) ∈ U.good ρ z
      rwa [e.symm_apply_apply]
    rw [Set.indicator_of_mem z₀]
    change _ = historyExp (S-(S-log (φ (e.symm (e y))).toReal))
    rw [e.symm_apply_apply,sub_sub_cancel]
    exact h.exact t
  have z₀ : e y ∉ D.good := by
    change e.symm (e y) ∉ U.good ρ z
    rwa [e.symm_apply_apply]
  rw [Set.indicator_of_notMem z₀,h.outside y t]

end KSVacuum.Haar.Forest.Rect.Slices
