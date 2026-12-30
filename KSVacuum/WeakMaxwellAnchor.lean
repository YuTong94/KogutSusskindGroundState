import KSVacuum.WeakMaxwellBlockClock

/-!
# The primitive at a retained anchor equals its blocked gauge parameter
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
variable {P : Mesh d N N (S*d) M M S} (h : Aligned P)
  (clock : ∀ i : ℤ, P.time.axis.t i = i*d) (w : Parameters N (S*d))

theorem stepped_eq (F G : ℤ → ℍ) (b : F 0 = G 0)
    (e : ∀ t, F (t+1) - F t = G (t+1) - G t) (t : ℤ) : F t = G t := by
  induction t using Int.induction_on with
  | zero => exact b
  | succ t ih =>
    have u := e (t:ℤ)
    rw [ih] at u
    exact sub_left_inj.mp u
  | pred t ih =>
    have u := e (-(t:ℤ)-1)
    rw [sub_add_cancel,ih] at u
    exact sub_right_inj.mp u

theorem Aligned.clock_match :
    clockSum (rate Ω w) (t*d) =
      clockSum (rate Ω (h.anchors.factor S (NeZero.pos d) w).2) t := by
  refine stepped_eq (fun i => clockSum (rate Ω w) (i*d)) _ (by simp [clockSum]) ?_ t
  intro i
  rw [add_mul,one_mul,clock_interval,clock_step,h.collect]

include clock
theorem Aligned.angle_match (v : Energy.Lattice) :
    angleAt w (blockOrigin P v) =
      angleAt (h.anchors.factor S (NeZero.pos d) w).2 v := by
  have e := fine_time (S := S) v.1 (⟨0,NeZero.pos d⟩ : Fin d)
  simp only [Nat.cast_zero,add_zero] at e
  simp only [angleAt,blockOrigin,clock,e,← P.east.base_cast,← P.north.base_cast,
    h.anchors.factor_based,h.anchors_embed]

theorem Aligned.gauge_match :
    gaugeAt Ω w ∘ blockOrigin P =
      gaugeAt Ω (h.anchors.factor S (NeZero.pos d) w).2 := by
  funext v
  have e := fine_sheet (S := S) Ω v.1 (⟨0,NeZero.pos d⟩ : Fin d)
  simp only [Nat.cast_zero,add_zero] at e
  rw [Function.comp_apply,gaugeAt,gaugeAt,h.angle_match clock w]
  simp only [blockOrigin,clock,e,h.clock_match]

end KSVacuum.QuotientVolume.Torus
