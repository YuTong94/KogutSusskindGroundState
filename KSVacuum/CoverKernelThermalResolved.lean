import KSVacuum.CoverKernelFineTerminal

/-!
# The terminal action and its quantitative identification on the entire closed test set
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

variable {X Y n l : ℕ} [NeZero X] [NeZero Y] {c B β x J : ℝ}

structure Resolved (U : GridLevel X Y c B β) (e : U.Links ≃ᵐ Terminal n l)
    (ρ z : ℝ) (G : Entries) (S E : ℝ) (φ : U.Links → ℝ≥0∞)
    (D : RestrictedAction (Bond n l) x J) : Prop where
  good : D.good = e.symm ⁻¹' U.good ρ z
  action : ∀ y, D.action y = S - log (φ (e.symm y)).toReal
  error : ∀ y ∈ D.good, |D.action y - U.energy G z (e.symm y)| ≤ E
  law : (U.haar.withDensity φ).map e = D.law S

section

variable {α A ρ z S E H : ℝ}
  {U : GridLevel X Y c B β} {G : Entries}
  {φ : U.Links → ℝ≥0∞} (h : U.Tracked ρ z G S E φ)
  (r : U.TraceData) (p : 0 < α) (b : 0 < z) (d : Series.Admissible G α A)
  (w : ReadyBounds α A B β ρ z)
variable
  (q : E ≤ H * U.sites) (e : U.Links ≃ᵐ Terminal n l)
  (m : MeasurePreserving e U.haar (product probability (Bond n l)))
  (a : ∀ y, e y ∈ box (Bond n l) x ↔ y ∈ box (Rect.Edge U.N U.M U.T) x)
  (u : x^2 ≤ √z) (v : terminalCost α A B β H * U.sites ≤ J)
include h r p b d w q m a u v


theorem resolve :
    ∃ D : RestrictedAction (Bond n l) x J, Resolved U e ρ z G S E φ D := by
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
  refine ⟨D,⟨rfl,fun _ => rfl,?_,(weighted m (g := D.good.indicator
    (fun y => ENNReal.ofReal (exp (S-D.action y)))) ?_).map_eq⟩⟩
  · intro y hy
    change |S-log (φ (e.symm y)).toReal - U.energy G z (e.symm y)| ≤ E
    rw [show S-log (φ (e.symm y)).toReal - U.energy G z (e.symm y) =
        -(log (φ (e.symm y)).toReal - (S - U.energy G z (e.symm y))) by ring,abs_neg]
    exact h.log_bound hy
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

end

end KSVacuum.Haar.Forest.Rect.Slices
