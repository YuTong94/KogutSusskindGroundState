import KSVacuum.WeakMaxwellResidual
import KSVacuum.WeakQuotientSum

/-!
# Returning from arbitrary internal gauge to the forest section preserves energy
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
variable {P : Mesh d N N (S*d) M M S} {I J K : Type}
  [Fintype I] [Fintype J] [Fintype K]
variable {p q : ℕ} {g f : Uneven.AxisMap p} {u v : Uneven.AxisMap q}
    {c C : ℝ} {D : Responses g f c} {E : Responses u v c}
variable {a : Anchors (NeZero.pos N) (NeZero.pos M)} {w : a.Crossings}
variable (Ω : GroupQ)
variable {b : Block.Data I J (a.Lost S d → ℝ) (Circle.Data N (S*d)) (Circle.Data M S) (K → ℝ)}
variable (h : Anchors.Adapted w (NeZero.pos d) (finRotate S) (seamAction Ω) b (readCircle P Ω))

omit [NeZero S] in
theorem representative_meas : Measurable
    (Circle.representative (NeZero.pos M) (T := S)) := by
  refine Measurable.of_eval fun i => ?_
  by_cases r : reserved (NeZero.pos M) i
  · simp only [Circle.representative,dite_eq_left r]
    exact measurable_const
  simp only [Circle.representative,dite_eq_right r]
  exact (PiLp.continuous_apply 2 (fun _ => ℝ) (angularIndex (NeZero.pos M) S ⟨i,r⟩)).measurable

include h
theorem restore_cost (s : Valid D N N) (X : Circle.Data N (S*d)) :
    circleCost D Ω (b.restore d (NeZero.pos d) (readCircle P Ω X)
      (b.block d (NeZero.pos d) X).2.2) = circleCost D Ω X := by
  have t := h.split_sections X
  rw [h.star] at t
  have r := h.split_restore (readCircle P Ω X) (b.block d (NeZero.pos d) X).2.2
  have e := h.split.injective (r.trans t.symm)
  rw [advance_cycle,rotate_cycle] at e
  unfold circleCost
  rw [← section_total Ω s (b.restore _ _ _ _),e,section_total Ω s]

variable (s : PeriodicStep P D E C)
include s

theorem restore_base (X : Circle.Data N (S*d)) (y : Circle.Data M S)
    (e : readCircle P Ω X = y) (m : excess P D E Ω X = 0) :
    excess P D E Ω (b.restore d (NeZero.pos d) y (b.block d (NeZero.pos d) X).2.2) = 0 := by
  subst y
  rw [excess,h.restore_read,restore_cost Ω h s.child X]
  exact m

theorem restore_translate (f : ∀ x y, b.free (x+y) = b.free x + b.free y)
    (y : Circle.Data M S) (r z : K → ℝ)
    (e : excess P D E Ω (b.restore d (NeZero.pos d) y r) = 0) :
    (d:ℝ) * circleCost D Ω (b.restore d (NeZero.pos d) y z) =
      circleCost E Ω y + (d:ℝ) * circleCost D Ω (b.U d (NeZero.pos d) (z-r)) := by
  have v := s.equal_energy Ω e (h.U_zero (z-r))
  rw [h.restore_read,Block.Data.U,← h.restore_add f,add_zero,add_sub_cancel] at v
  exact v

end KSVacuum.QuotientVolume.Torus
