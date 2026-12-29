import KSVacuum.CoverKernelThermalCorner
import KSVacuum.ColourRotation
import KSVacuum.RectTreeAction

/-!
# The terminal seam as a change of frame on all temporal sheets
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))

def spin (Ω : GroupQ) (i : Fin n) := turn (TerminalChart.seam Ω i)

def layer (n : ℕ) [NeZero n] (t : ℤ) := residue (NeZero.pos n) t

def sheet (n : ℕ) (Ω : GroupQ) (t : ℤ) := Ω ^ (t / (n:ℤ))

theorem layer_step (t : ℤ) : layer n (t+1) = finRotate n (layer n t) := by
  open Fin.CommRing in
    simp [layer,← Slices.coord_cast,finRotate_apply]

theorem sheet_step (t : ℤ) :
    sheet n Ω (t+1) = sheet n Ω t * TerminalChart.seam Ω (layer n t) := by
  have p : (0:ℤ) < n := by exact_mod_cast NeZero.pos n
  have q := Int.emod_nonneg t p.ne'
  have h := Int.emod_lt_of_pos t p
  have k : (t+1)/(n:ℤ) = (t%(n:ℤ)+1)/(n:ℤ) + t/(n:ℤ) := by
    have e : t+1 = (t%(n:ℤ)+1)+(t/(n:ℤ))*(n:ℤ) := by
      linarith only [Int.emod_add_ediv_mul t (n:ℤ)]
    rw [e,Int.add_mul_ediv_right _ _ p.ne']
  have m : ((layer n t).val : ℤ) = t % (n:ℤ) := residue_cast _ _
  rw [sheet,sheet,k,add_comm,zpow_add,TerminalChart.seam]
  split
  · rw [show t%(n:ℤ)+1 = (n:ℤ) by omega,Int.ediv_self p.ne',zpow_one]
  · rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ t%(n:ℤ)+1) (by omega),zpow_zero]

theorem layer_first (i : Fin n) : layer n i.val = i := residue_nat _ _

omit [NeZero n] in
theorem sheet_first (i : Fin n) : sheet n Ω i.val = 1 := by
  rw [sheet,Int.ediv_eq_zero_of_lt (by simp) (by exact_mod_cast i.isLt),zpow_zero]

theorem sheet_root [NeZero L] (x : Vert L L n) : sheet n Ω (root x).1 = 1 :=
  sheet_first Ω ⟨x.2.2.val,ZMod.val_lt _⟩

theorem project_corner (u : Energy.Lattice) :
    project L L n u = corner L (layer n u.1) u.2 := by
  simp [project,TerminalChart.corner,layer,← Slices.coord_cast]

theorem turn_one (q : ℍ) : turn 1 q = q := by
  change reprQ 1 * q * star (reprQ 1) = q
  simp

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
