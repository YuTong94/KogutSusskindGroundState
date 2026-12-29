import KSVacuum.RootedJetGridWindows
import KSVacuum.VarianceSymmetryHistoryReady

/-!
# Uniform small-spacing range for all permitted grids
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)

theorem finite_small {I : Type} (s : Finset I) (P : I → ℝ → Prop)
    (e : ∀ i ∈ s, Weak.small (P i)) : Weak.small fun z => ∀ i ∈ s, P i z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  | @insert a s _ ih =>
    have v := ih (fun i hi => e i (mem_insert_of_mem hi))
    apply ((e a (mem_insert_self ..)).and v).mono
    intro z _ _ w i hi
    rcases mem_insert.mp hi with rfl|u
    · exact w.1
    exact w.2 i u

def WindowRatios (W : Finset (Σ k : ℕ, Window k)) (B β : ℝ) : Prop :=
  ∀ a ∈ W, RatioOK a.1 (ratePrice B β)

theorem standard_ratios (h : Elliptic.Rate B β) :
    ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m, WindowRatios (standardWindows m hm) B β := by
  obtain ⟨k,d⟩ := eventually_atTop.1 (price_ready β h)
  filter_upwards [eventually_ge_atTop k] with m e hm a ha
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  exact d r.1 (e.trans (mem_Icc.mp r.2).1)

theorem history_windows (q : WindowRatios W B β) (p : 0 < α) (b : 0 < B)
    (m : 0 < ρ) (A : ℝ) :
    Weak.small fun z => ∀ a ∈ W, HistoryReady a.2 α A B β ρ z :=
  finite_small W (fun a z => HistoryReady a.2 α A B β ρ z)
    (fun a e => history_ready a.2 p b m (q a e) A)

theorem GridMove.Room.fits {h : GridMove U V} {z : ℝ} (u : h.Room α A z) :
    h.Fits α A :=
  (FitsWindow.mono u (le_max_left ..)).mono (le_max_left ..)

end KSVacuum.Haar.Forest.Rect.Mesh
