import KSVacuum.WeakMaxwellLetter

/-!
# Spatial and temporal curls of the lifted letters at the seam
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))

variable (t : Fin n) (v : Site) (i : Axis) (a : Fin 3)
open Coordinates

def mixedAt (t : Fin n) (v : Site) (i : Axis) :=
  Coordinates.spatial hl z t v i + temporal hl z t (move v i 1) -
    spin Ω t (Coordinates.spatial hl z (finRotate n t) v i) - temporal hl z t v

omit [NeZero n] in
theorem curl_skew : (Hodge.curl (Coordinates.spatial hl z t) v).re = 0 := by
  have h (v i) := spatial_angular hl z t v i
  simp only [Hodge.curl,Hodge.fwd,Hodge.component,Quaternion.re_sub,h,sub_zero]

omit [NeZero n] in
theorem mixed_skew : (mixedAt hl Ω z t v i).re = 0 := by
  have h (t v i) := spatial_angular hl z t v i
  simp only [mixedAt,spin,Quaternion.re_sub,Quaternion.re_add,turn_re,h,temporal_skew,
    add_zero,sub_zero]

theorem at_x :
    letter hl Ω z (t.val,0,v) = Coordinates.spatial hl z t v .x := by
  rw [letter]
  simp [sheet_first,layer_first,turn_one]

theorem at_y :
    letter hl Ω z (t.val,1,v) = Coordinates.spatial hl z t v .y := by
  rw [letter]
  simp [sheet_first,layer_first,turn_one]

theorem at_time : letter hl Ω z (t.val,2,v) = temporal hl z t v := by
  rw [letter]
  simp [sheet_first,layer_first,turn_one]

theorem next_x : letter hl Ω z ((t.val:ℤ)+1,0,v) =
    spin Ω t (Coordinates.spatial hl z (finRotate n t) v .x) := by
  rw [letter]
  simp [sheet_step,layer_step,sheet_first,layer_first,spin]

theorem next_y : letter hl Ω z ((t.val:ℤ)+1,1,v) =
    spin Ω t (Coordinates.spatial hl z (finRotate n t) v .y) := by
  rw [letter]
  simp [sheet_step,layer_step,sheet_first,layer_first,spin]

theorem curl_read :
    horizontal (data hl Ω z a) t.val v.1 v.2 =
      (coord a (Hodge.curl (Coordinates.spatial hl z t) v) : ℂ) := by
  simp only [horizontal,Uneven.Slab.Elliptic.PeriodicGrid.Forms.turn,data,at_x,at_y,
    Hodge.curl,Hodge.fwd,Hodge.component,map_sub,Complex.ofReal_sub]
  rfl

theorem mixed_read :
    Energy.Flow.vertical (data hl Ω z a) (Slices.axis i) t.val v.1 v.2 =
      -(coord a (mixedAt hl Ω z t v i) : ℂ) := by
  cases i <;>
    simp [Energy.Flow.vertical,Uneven.Slab.Elliptic.PeriodicGrid.Forms.jump,
      data,Slices.axis,directions,at_x,at_y,at_time,next_x,next_y,mixedAt,move] <;>
    ring

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
