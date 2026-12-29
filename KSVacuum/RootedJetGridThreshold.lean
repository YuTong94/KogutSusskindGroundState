import KSVacuum.RootedJetGridIteration
import KSVacuum.RootedJetGridRates
import KSVacuum.RootedJetGridRoom

/-!
# A uniform spacing threshold in the two period ranges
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
variable {D b : ℝ} {z : ℕ → ℝ} {G : Entries}
  (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0) (e : z n ≤ b)
attribute [local irreducible] physicalRate physicalCharge depthAt flatExponent uniformCap

def GridRun.Periods (z : ℕ → ℝ) (L : ℝ) :=
  ∀ i < n, L * Weak.R (z i) < (t.level (i+1)).N ∧
    L * Weak.R (z i) < (t.level (i+1)).M ∧ L * Weak.R (z i) < (t.level (i+1)).T

def SpacingBound (W : Finset (Σ k : ℕ, Window k)) (α A B β ρ b : ℝ) :=
  ∀ z, 0 < z → z ≤ b → 1 ≤ Weak.R z ∧ ∀ a ∈ W, HistoryReady a.2 α A B β ρ z

theorem spacing_bound (q : WindowRatios W B β) (p : 0 < α) (v : 0 < B)
    (m : 0 < ρ) (A : ℝ) : Weak.small (SpacingBound W α A B β ρ) := by
  obtain ⟨c,l,r,h⟩ := (Weak.log_large 0).and (history_windows q p v m A)
  refine ⟨c,l,r,?_⟩
  intro b _ f z hz u
  have a := h z hz (u.trans f)
  exact ⟨(le_max_left ..).trans a.1,a.2⟩

namespace GridRun
variable (r : SpacingBound W α A B β ρ b)
  (w : t.Periods z (periodFactor W α A B β))
include u s p e r

theorem ready_at (i : ℕ) (d : i < n) :
    HistoryReady (t.move i d).w α A B β ρ (z i) :=
  (r _ (t.positive s p d.le) ((t.growing s p d.le le_rfl).trans e)).2 _ (u i d)

include w in
theorem room_at (i : ℕ) (d : i < n) : (t.move i d).Room α A (z i) := by
  obtain ⟨a,m,f⟩ := w i d
  exact (t.move i d).room_of_period (u i d)
    (r _ (t.positive s p d.le) ((t.growing s p d.le le_rfl).trans e)).1 a m f

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
