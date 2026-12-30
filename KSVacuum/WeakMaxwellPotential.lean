import KSVacuum.WeakMaxwellPrimitive

/-!
# Lifting based spatial and temporal gauge increments to the same primitive
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
open Physical.PW.Micro Oscillator.Colour KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (Ω : GroupQ) (u : Parameters N S)
open Haar.Forest.Rect
variable (t x y : ℤ)

def gaugeLinks :=
  fromCircle (Circle.shift (NeZero.pos N) (finRotate S) (seamAction Ω) u)

theorem gauge_x :
    periodize (gaugeLinks Ω u) (t,0,x,y) =
      angleAt u (t,x+1,y) - angleAt u (t,x,y) := by
  have e : spatialSiteEquiv N ((x+1:ℤ),y) =
      Haar.target (NeZero.pos N) (spatialSiteEquiv N (x,y),.x) := by
    simpa [spatialStep] using spatial_target (NeZero.pos N) (x,y) .x
  have q : (ZMod.finEquiv S).symm (t:ZMod S) = layer S t := Slices.coord_cast _ _
  change Atlas.embed (fun i =>
    Circle.shift (NeZero.pos N) (finRotate S) (seamAction Ω) u
      ((ZMod.finEquiv S).symm (t:ZMod S),.inl (spatialSiteEquiv N (x,y),.x),i)) = _
  rw [q,angleAt,angleAt,← map_sub]
  simp only [e]
  rfl

theorem gauge_y :
    periodize (gaugeLinks Ω u) (t,1,x,y) =
      angleAt u (t,x,y+1) - angleAt u (t,x,y) := by
  have e : spatialSiteEquiv N (x,(y+1:ℤ)) =
      Haar.target (NeZero.pos N) (spatialSiteEquiv N (x,y),.y) := by
    simpa [spatialStep] using spatial_target (NeZero.pos N) (x,y) .y
  have q : (ZMod.finEquiv S).symm (t:ZMod S) = layer S t := Slices.coord_cast _ _
  change Atlas.embed (fun i =>
    Circle.shift (NeZero.pos N) (finRotate S) (seamAction Ω) u
      ((ZMod.finEquiv S).symm (t:ZMod S),.inl (spatialSiteEquiv N (x,y),.y),i)) = _
  rw [q,angleAt,angleAt,← map_sub]
  simp only [e]
  rfl

theorem gauge_t :
    periodize (gaugeLinks Ω u) (t,2,x,y) =
      spin Ω (layer S t) (angleAt u (t+1,x,y)) - angleAt u (t,x,y) +
        rootAngle u (layer S t) := by
  have q : (ZMod.finEquiv S).symm (t:ZMod S) = layer S t := Slices.coord_cast _ _
  change Atlas.embed (fun i =>
    Circle.shift (NeZero.pos N) (finRotate S) (seamAction Ω) u
      ((ZMod.finEquiv S).symm (t:ZMod S),.inr (spatialSiteEquiv N (x,y)),i)) = _
  simp only [q,angleAt,rootAngle,layer_step,← seam_embed,← map_sub,← map_add]
  rfl

theorem gauge_lift :
    unfoldField Ω (gaugeLinks Ω u) = difference (gaugeAt Ω u) := by
  funext e
  rcases e with ⟨t,i,x,y⟩
  rw [unfoldField,difference]
  fin_cases i
  · change Oscillator.Colour.turn (sheet S Ω t) (periodize (gaugeLinks Ω u) (t,0,x,y)) =
      gaugeAt Ω u (t,x+1,y) - gaugeAt Ω u (t,x,y)
    rw [gauge_x,map_sub]
    exact (add_sub_add_right_eq_sub _ _ (clockSum (rate Ω u) t)).symm
  · change Oscillator.Colour.turn (sheet S Ω t) (periodize (gaugeLinks Ω u) (t,1,x,y)) =
      gaugeAt Ω u (t,x,y+1) - gaugeAt Ω u (t,x,y)
    rw [gauge_y,map_sub]
    exact (add_sub_add_right_eq_sub _ _ (clockSum (rate Ω u) t)).symm
  change Oscillator.Colour.turn (sheet S Ω t) (periodize (gaugeLinks Ω u) (t,2,x,y)) =
    gaugeAt Ω u (t+1,x,y) - gaugeAt Ω u (t,x,y)
  rw [gauge_t,map_add,map_sub]
  change _ + rate Ω u t = gaugeAt Ω u (t+1,x,y) - gaugeAt Ω u (t,x,y)
  rw [← clock_step (rate Ω u) t,gaugeAt,gaugeAt]
  simp only [sheet_step,turn_comp,TreeChart.Twisted.spin]
  exact (add_sub_add_comm _ _ _ _).symm

end KSVacuum.QuotientVolume.Torus
