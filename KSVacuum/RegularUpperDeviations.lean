import KSVacuum.RegularUpperShort

/-!
# The failed-tile probability bound for an arbitrary earlier moment domain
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

theorem history_exp_cut {w : ℝ≥0∞} {C G : ℝ}
    (h : historyExp G * w ≤ historyExp C) (q : C ≤ G/2) :
    w ≤ historyExp (-(G/2)) := by
  calc
    w = historyExp (-G) * (historyExp G * w) := by
      rw [← mul_assoc,← historyExp_add,neg_add_cancel]
      simp [historyExp]
    _ ≤ historyExp (-G) * historyExp C := mul_le_mul_right h _
    _ ≤ historyExp (-(G/2)) := by rw [← historyExp_add,historyExp_le]; linarith

namespace GridRun
variable (t : GridRun X Y c B β n) (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0)
  (a : j ≤ i) (b : i ≤ n) (l : i ≤ j + r)

variable (hρ : 0 < ρ) (q : 0 < θ) (c₀ : ShortReady W r ρ θ H (z i))
  {ν : Measure (t.level 0).Links} {L D : Set (t.level 0).Links}
  (d : ∀ x ∈ D, (t.level i).many ρ (z i) (t.historyField i b x))
include u s p a b l hρ q c₀ d

theorem deviations (cut : MeasurableSet L)
    (m : (∫⁻ x in L, (t.level j).tilt θ (z j) (t.historyField j (a.trans b) x) ∂ν) ≤
      historyExp (H * (t.level j).sites * log (2 / z j))) :
    ν (D ∩ L) ≤
      historyExp (-(tileGain W r ρ θ / 2) * (t.level i).tiles * z i ^ (-Scales.q)) := by
  let F := {x | (t.level i).many ρ (z i) (t.historyField i b x)}
  have f : MeasurableSet F := t.historyField_measurable b ((t.level i).many_closed _ _).measurableSet
  have e : D ∩ L ⊆ F ∩ L := Set.inter_subset_inter (fun x hx => d x hx) (Set.Subset.refl _)
  refine (measure_mono e).trans ?_
  let G := tileGain W r ρ θ * (t.level i).tiles * z i ^ (-Scales.q)
  have z₀ : H * (t.level j).sites * log (2 / z j) ≤ G / 2 :=
    (t.short_cost u s p a b l c₀).trans_eq (by unfold G; ring)
  rw [show -(tileGain W r ρ θ / 2) * (t.level i).tiles * z i ^ (-Scales.q) =
    -(G/2) by unfold G; ring]
  refine history_exp_cut (le_trans ?_ m) z₀
  rw [← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set (Set.inter_subset_right (s := F) (t := L)))
  exact setLIntegral_mono' (f.inter cut) fun _ y =>
    historyExp_le.mpr (t.pulled_gain u s p a b l hρ q y.1)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
