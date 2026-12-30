import KSVacuum.WeakMaxwellReads

/-!
# The closing link cancels every time a covering path crosses the seam
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))

local instance : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ _

theorem word_turn (g : GroupQ) (q : ℍ) :
    word [turn g q] = reprQ g * NormedSpace.exp ((1/2:ℝ) • q) * reprQ g⁻¹ := by
  rw [word_single,← map_smul]
  change NormedSpace.exp ((g:ℍ) * ((1/2:ℝ) • q) * ((g⁻¹:GroupQ):ℍ)) =
    (g:ℍ) * NormedSpace.exp ((1/2:ℝ) • q) * ((g⁻¹:GroupQ):ℍ)
  rw [Unitary.coe_inv,NormedSpace.exp_conj _ _ (Atlas.unit_ne g)]

def sheetGauge (n : ℕ) (Ω : GroupQ) (u : Energy.Lattice) := sheet n Ω u.1

variable [NeZero L]

def chartLinks := Slices.latticeBonds L n (TerminalChart.edge hl Ω z)

theorem chart_space (t : ℤ) (v : Site) (i : Axis) :
    reprQ (chartLinks hl Ω z (project L L n (t,v),Slices.axis i)) =
      NormedSpace.exp ((1/2:ℝ) • Coordinates.spatial hl z (layer n t) v i) := by
  rw [chartLinks,project_corner,corner_link hl,edge_space,expLinks,one_smul]

theorem chart_time (t : ℤ) (v : Site) :
    reprQ (chartLinks hl Ω z (project L L n (t,v),2)) =
      NormedSpace.exp ((1/2:ℝ) • Coordinates.temporal hl z (layer n t) v) *
        reprQ (TerminalChart.seam Ω (layer n t)) := by
  rw [chartLinks,project_corner,corner_bridge hl,edge_time]
  rfl

theorem single_lift (e : Index) :
    Tracks (sheetGauge n Ω) (origin e) (Energy.Flow.tip e) [letter hl Ω z e]
      (chartLinks hl Ω z (project L L n (origin e),e.2.1)) := by
  rcases e with ⟨t,i,v⟩
  fin_cases i
  · change word [turn (sheet n Ω t) (Coordinates.spatial hl z (layer n t) v .x)] =
      reprQ (sheet n Ω t * chartLinks hl Ω z (project L L n (t,v),Slices.axis .x) *
        (sheet n Ω t)⁻¹)
    rw [word_turn,map_mul,map_mul,chart_space]
  · change word [turn (sheet n Ω t) (Coordinates.spatial hl z (layer n t) v .y)] =
      reprQ (sheet n Ω t * chartLinks hl Ω z (project L L n (t,v),Slices.axis .y) *
        (sheet n Ω t)⁻¹)
    rw [word_turn,map_mul,map_mul,chart_space]
  change word [turn (sheet n Ω t) (Coordinates.temporal hl z (layer n t) v)] =
    reprQ (sheet n Ω t * chartLinks hl Ω z (project L L n (t,v),2) *
      (sheet n Ω (t+1))⁻¹)
  rw [word_turn,sheet_step,mul_inv_rev,map_mul,map_mul,map_mul,chart_time]
  simp only [mul_assoc,← map_mul,mul_inv_cancel_left]

theorem route_lift (x : Vert L L n) (e : Index) :
    word (route (letter hl Ω z) (root x) e) =
      reprQ (loop (chartLinks hl Ω z) x (displace (root x) (origin e)) e.2.1) := by
  have h := tracks_loop (root x) e (single_lift hl Ω z)
  rw [Tracks,sheetGauge,sheet_root,root_projects,one_mul,inv_one,mul_one] at h
  exact h

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
